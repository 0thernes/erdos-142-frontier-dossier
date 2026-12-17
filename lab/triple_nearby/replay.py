# SPDX-License-Identifier: Apache-2.0
"""Run via lake env python -B /path/to/lab/triple_nearby/replay.py in pinned Mathlib."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
NEEDED = ['move_pair', 'midpoint_bound', 'nearby_upper', 'nearby_attain', 'strip_decay', 'discrepancy_iff', 'nearby_iff']
MODULES = ['Nearby', 'NearbyLimit']

def run(cmd, cwd, env):
    proc = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf8", errors="replace")
    if proc.returncode:
        raise SystemExit(proc.stdout)
    return proc.stdout.strip()

def main():
    env = dict(os.environ)
    if run(["git", "rev-parse", "HEAD"], Path.cwd(), env) != PIN:
        raise SystemExit("Run from Mathlib at " + PIN)
    lean = shutil.which(env.get("LEAN", "lean"))
    if not lean or "version 4.35.0," not in run([lean, "--version"], HERE, env):
        raise SystemExit("Expected Lean 4.35.0")
    sources = []
    for root, name in ((HERE.parent, "inputs.sha256"), (HERE, "SHA256SUMS")):
        for line in (HERE / name).read_text("utf8").splitlines():
            digest, rel = line.split("  ", 1)
            path = (root / rel).resolve()
            if root not in path.parents:
                raise SystemExit("Unexpected path")
            data = path.read_bytes()
            if path.suffix != ".pdf":
                data = data.replace(b"\r\n", b"\n")
            if hashlib.sha256(data).hexdigest() != digest:
                raise SystemExit("Hash mismatch for " + rel)
            if root == HERE.parent and path.suffix == ".lean":
                sources.append(path)
    if len(sources) != 23:
        raise SystemExit("Expected 23 prerequisite modules")
    sources.extend(HERE / (mod + ".lean") for mod in MODULES)
    reports = {}
    lines = []
    with tempfile.TemporaryDirectory(prefix="triple-nearby-") as tmp:
        env["LEAN_PATH"] = os.pathsep.join([tmp] + [
            str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p])
        for src in sources:
            data = src.read_bytes().replace(b"\r\n", b"\n")
            if re.search(rb"\b(sorry|admit|native_decide|axiom|unsafe)\b", data):
                raise SystemExit("Unexpected construct in " + src.name)
            Path(tmp, src.name).write_bytes(data)
            output = run([lean, "-j1", "-DwarningAsError=true", "-o", src.stem + ".olean", src.name], tmp, env)
            print(src.name, flush=True)
            if src.parent == HERE:
                lines.append(hashlib.sha256(data).hexdigest() + "  " + src.name)
            for thm, dep in re.findall(r"'EdgeTransfer\.Parity\.([^']+)' depends on axioms:\s*\[([^]]*)\]", output):
                if set(dep.split(", ")) - ALLOWED:
                    raise SystemExit("Unexpected dependency in " + thm)
                reports[thm] = dep
    lines.extend(t + " [" + reports[t] + "]" for t in NEEDED)
    if lines != (HERE / "replay.txt").read_text("utf8").splitlines():
        raise SystemExit("Output differs from the recorded results")
    search = run([sys.executable, "-B", "gaps.py"], HERE, env)
    if search.splitlines() != (HERE / "checks.txt").read_text("utf8").splitlines():
        raise SystemExit("Finite search differs from the recorded results")
    print("PASS 25 modules, seven dependency reports and 36 finite searches")

if __name__ == "__main__":
    main()
