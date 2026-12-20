# SPDX-License-Identifier: Apache-2.0
"""Check the four triple studies without reusing local study build products."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

LAB = Path(__file__).resolve().parents[1] / "lab"
PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"
MODULES = {
    "edge_transfer": "Context Collision Degree Obstruction RankBound Interp TwoSquares "
                     "Compose Threshold Frontier Limit EdgeTransfer Squared",
    "triple_cutoff": "PairMarks Spacing Bill PairUpper FaceTransfer Matching RothBridge "
                     "MatchLimit TripleCutoff",
    "triple_endpoint": "EndFinite EndLimit GoodPowers Endpoint",
    "triple_nearby": "Nearby NearbyLimit",
    "triple_bands": "BandFinite BandCount BandReal Bands",
}
PAPERS = {"triple_cutoff": "TripleCutoff", "triple_endpoint": "Endpoint",
          "triple_nearby": "Nearby", "triple_bands": "Bands"}
AXIOMS = "propext, Classical.choice, Quot.sound"
REPORT = re.compile(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def data(path):
    raw = path.read_bytes()
    return raw if path.suffix == ".pdf" else raw.replace(b"\r\n", b"\n")


def digest(path):
    return hashlib.sha256(data(path)).hexdigest()


def check_list(path, root):
    inventory = {}
    for line in path.read_text("utf8").splitlines():
        value, name = line.split("  ", 1)
        source = root / name
        require(source.resolve().is_relative_to(root.resolve()) and
                source.resolve() == source and source.is_file(), f"Invalid path {name}")
        require(name not in inventory and value == digest(source), f"Hash or duplicate {name}")
        inventory[name] = value
    return inventory


def inspect(lab):
    sources = {}
    reports = set()
    for folder, modules in MODULES.items():
        here = lab / folder
        inventory = check_list(here / "SHA256SUMS", here)
        prior = set(sources.values())
        if folder in ("triple_endpoint", "triple_nearby", "triple_bands"):
            inputs = check_list(here / "inputs.sha256", lab)
            expected = {p.relative_to(lab).as_posix() for p in prior
                        if p.parent.name in ("edge_transfer", "triple_cutoff")}
            if folder != "triple_endpoint":
                expected.add("triple_endpoint/EndFinite.lean")
            if folder == "triple_nearby":
                expected.add("triple_cutoff/compare.py")
            require(expected == set(inputs), f"Missing or extra inputs in {folder}")
        for mod in modules.split():
            p = here / (mod + ".lean")
            require(p.name in inventory and p.name not in sources, f"Unregistered source {p}")
            require(not re.search(rb"\b(sorry|admit|axiom|native_decide|unsafe)\b", data(p)),
                    f"Review this source before replay: {p}")
            sources[p.name] = p
        if folder == "edge_transfer":
            continue
        require(set(inventory) == {p.name for p in here.iterdir()
                                  if p.is_file() and p.name != "SHA256SUMS"},
                f"Incomplete inventory in {folder}")
        stem = PAPERS[folder]
        require({stem+".tex", stem+".pdf", "replay.txt", "replay.py", "README.md"} <= set(inventory),
                f"Missing paper or replay in {folder}")
        require(data(here / (stem+".pdf")).startswith(b"%PDF-"), f"Invalid PDF header in {folder}")
        lines = (here / "replay.txt").read_text("utf8").splitlines()
        listed = [line.split() for line in lines if line.endswith(".lean")]
        required = sources if folder == "triple_cutoff" else {
            name: p for name, p in sources.items() if p.parent == here}
        require(listed == [[digest(p), name] for name,p in required.items()],
                f"Source order or digest mismatch in {folder}")
        prefix = "EdgeTransfer." if folder == "triple_cutoff" else "EdgeTransfer.Parity."
        for line in lines:
            if " [" in line:
                name, deps = line.split(" [", 1)
                require(deps == AXIOMS + "]" and prefix+name not in reports,
                        f"Unexpected report {line}")
                reports.add(prefix + name)
    require(len(sources) == 32 and len(reports) == 33, "Unexpected proof scope")
    return sources, reports


def run(cmd, cwd, env=None):
    p = subprocess.run(cmd, cwd=cwd, env=env, text=True, encoding="utf8", errors="replace",
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        raise SystemExit(f"{cmd[0]} exited with {p.returncode}\n{p.stdout}")
    return p.stdout.strip()


def rebuild(sources, expected):
    root = Path.cwd()
    require(run(["git", "rev-parse", "HEAD"], root) == PIN, "Use the pinned Mathlib checkout")
    require(not run(["git", "status", "--porcelain", "--untracked-files=no"], root),
            "Tracked Mathlib files differ from the pinned revision")
    lean = run(["lake", "env", "lean", "--print-prefix"], root).splitlines()[-1]
    compiler = Path(lean) / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    version = run([compiler, "--version"], root)
    require("version 4.35.0," in version, version)
    print(version, PIN, flush=True)
    paths = run(["lake", "env", sys.executable, "-c",
                 "import os;print(os.environ['LEAN_PATH'])"], root).splitlines()[-1]
    roots = [Path(p).resolve() for p in paths.split(os.pathsep) if p]
    found = {}
    with tempfile.TemporaryDirectory(prefix="triple-check-") as tmp:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([tmp, *map(str, roots)])
        for name, source in sources.items():
            Path(tmp, name).write_bytes(data(source))
            output = run([compiler, "-j1", "-DwarningAsError=true", "-o",
                          source.stem + ".olean", name], tmp, env)
            for theorem, deps in REPORT.findall(output):
                require(set(deps.split(", ")) <= set(AXIOMS.split(", ")),
                        f"New dependency for {theorem}: {deps}")
                if theorem in expected:
                    require(deps == AXIOMS, f"Dependency drift for {theorem}: {deps}")
                    found[theorem] = deps
            print(digest(source), name, flush=True)
    require(set(found) == expected, f"Missing reports {sorted(expected-set(found))}")
    for theorem in sorted(found):
        print(theorem, "[" + found[theorem] + "]")
    print("PASS clean compilation of 32 modules and 33 named dependency reports")


def finite(lab):
    for folder, name in (("triple_cutoff", "verify.py"), ("triple_nearby", "gaps.py")):
        here = lab / folder
        got = run([sys.executable, "-B", name], here)
        require(got.splitlines() == (here / "checks.txt").read_text("utf8").splitlines(),
                f"Finite result changed in {folder}")
        print("PASS", folder, "finite output for lengths 3 through 38")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="also compile from the pinned Mathlib root")
    parser.add_argument("--imports", action="store_true", help="only print Mathlib cache targets")
    args = parser.parse_args()
    files, expected = inspect(LAB)
    if args.imports:
        print(" ".join(sorted({item for p in files.values() for item in
              re.findall(r"^import (Mathlib\.[\w.]+)", p.read_text("utf8"), re.M)})))
    else:
        print("PASS study inventories, input sets and recorded source hashes", flush=True)
        finite(LAB)
        if args.lean:
            rebuild(files, expected)
        else:
            print("Lean compilation skipped. Use --lean from the pinned Mathlib root.")
