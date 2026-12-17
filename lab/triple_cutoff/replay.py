# SPDX-License-Identifier: Apache-2.0
"""Run via lake env python -B /path/to/lab/triple_cutoff/replay.py in pinned Mathlib."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "edge_transfer"
PRIOR = "Context Collision Degree Obstruction RankBound Interp TwoSquares Compose Threshold Frontier Limit EdgeTransfer Squared".split()
PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
RESULTS = set(['face_lower_general', 'face_lower', 'face_upper', 'Parity.exact_triple', 'Parity.cutoff_iff', 'Parity.match_cost', 'Parity.bill', 'Parity.spacing', 'Parity.triple_density', 'Parity.finite', 'Parity.triple_limsup', 'Parity.requested_bound'])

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
    for folder in (HERE, BASE):
        for line in (folder / "SHA256SUMS").read_text("utf8").splitlines():
            digest, name = line.split("  ", 1)
            if Path(name).name != name:
                raise SystemExit("Unexpected path in checksum list")
            b = (folder / name).read_bytes()
            if not name.endswith(".pdf"):
                b = b.replace(b"\r\n", b"\n")
            if hashlib.sha256(b).hexdigest() != digest:
                raise SystemExit("Checksum mismatch for " + name)
    for mod in PRIOR + ['PairMarks', 'Spacing', 'Bill', 'PairUpper', 'FaceTransfer', 'Matching', 'RothBridge', 'MatchLimit', 'TripleCutoff']:
        src = (BASE if mod in PRIOR else HERE) / (mod + ".lean")
        declared = {line.split("  ",1)[1] for line in (src.parent / "SHA256SUMS").read_text("utf8").splitlines()}
        if src.name not in declared:
            raise SystemExit("Source missing from manifest " + src.name)
    reports = set()
    with tempfile.TemporaryDirectory(prefix="triple-") as tmp:
        env["LEAN_PATH"] = os.pathsep.join([tmp] + [
            str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p])
        for mod in PRIOR + ['PairMarks', 'Spacing', 'Bill', 'PairUpper', 'FaceTransfer', 'Matching', 'RothBridge', 'MatchLimit', 'TripleCutoff']:
            src = (BASE if mod in PRIOR else HERE) / (mod + ".lean")
            data = src.read_bytes().replace(b"\r\n", b"\n")
            if re.search(rb"\b(sorry|admit|native_decide|axiom|unsafe)\b", data):
                raise SystemExit("Unexpected construct in " + mod)
            Path(tmp, src.name).write_bytes(data)
            output = run([lean, "-j1", "-DwarningAsError=true", "-o", mod + ".olean", src.name], tmp, env)
            print(hashlib.sha256(data).hexdigest(), src.name, flush=True)
            for thm, deps in re.findall(r"'EdgeTransfer\.([^']+)' depends on axioms:\s*\[([^]]*)\]", output):
                if set(deps.split(", ")) - ALLOWED:
                    raise SystemExit("Unexpected dependency in " + thm)
                reports.add(thm)
                if thm in RESULTS:
                    print(thm, deps)
    if not RESULTS <= reports:
        raise SystemExit("Missing dependency reports " + str(RESULTS - reports))
    got = run([sys.executable, "-B", "verify.py"], HERE, env)
    if got != (HERE / "checks.txt").read_text("utf8").strip():
        raise SystemExit("Unexpected finite-check output\n" + got)
    print(got)
    print("PASS 22 Lean modules and 12 headline dependency reports")

if __name__ == "__main__":
    main()
