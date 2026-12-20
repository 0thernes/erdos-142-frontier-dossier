"""Check pinned studies, finite controls and tamper rejection without compiling Lean."""
import argparse
import hashlib
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

LAB = Path(__file__).resolve().parents[1] / "lab"
ORBIT = LAB / "orbit_transfer"
SQUARE = LAB / "square_increment"


def reject(operation):
    try:
        operation()
    except ValueError:
        return
    raise RuntimeError("A negative control was accepted")


def main():
    if not __debug__:
        raise RuntimeError("Python optimization disables assertions in finite controls")
    orbit = runpy.run_path(str(ORBIT / "replay.py"))
    square = runpy.run_path(str(SQUARE / "replay.py"))
    files = orbit["sources"](LAB)
    orbit["verify_sources"](files)
    square["check_sources"]()
    expected = {p for p in files if p.parent == ORBIT} | {SQUARE / "Sliding.lean"}
    actual = {p for d in (ORBIT, SQUARE) for p in d.rglob("*.lean")}
    if expected != actual:
        raise ValueError(f"Unexpected Lean inventory: {expected ^ actual}")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--imports", action="store_true", help="print verified Mathlib cache targets only")
    if parser.parse_args().imports:
        modules = {name for p in set(files) | expected for name in
                   re.findall(r"^import (Mathlib\.[\w.]+)$", p.read_text(encoding="utf8"), re.M)}
        if not modules:
            raise ValueError("No Mathlib imports found")
        print(" ".join(sorted(modules)))
        return
    reports = (ORBIT / "axioms.txt").read_text(encoding="utf8").splitlines()
    if len(reports) != 69:
        raise ValueError("Expected 69 OrbitTransfer dependency reports")
    offset = 0
    for path in files:
        source = path.read_text(encoding="utf-8-sig")
        count = len(re.findall(r"^#print axioms ", source, re.M))
        orbit["check"](source, reports[offset:offset + count])
        offset += count
    if offset != len(reports):
        raise ValueError("Unmatched dependency reports")
    with tempfile.TemporaryDirectory() as td:
        changed = Path(td) / files[-1].name
        changed.write_bytes(files[-1].read_bytes() + b"\n")
        reject(lambda: orbit["verify_sources"](files[:-1] + [changed]))
    reject(lambda: orbit["check"]("#print axioms test", ["'test' depends on axioms: [sorryAx]"]))
    for directory in (ORBIT, SQUARE):
        text = (directory / "README.md").read_text(encoding="utf8")
        for link in re.findall(r"\]\(([^)]+)\)", text):
            if "://" not in link and not (directory / link.split("#")[0]).is_file():
                raise ValueError(f"Missing local link in {directory.name}: {link}")
    for paper in (ORBIT / "Transfer", ORBIT / "Packing", SQUARE / "Square"):
        source = paper.with_suffix(".tex").read_text(encoding="utf8")
        for part in re.findall(r"\\input\{([^}]+)\}", source):
            if not (paper.parent / part).with_suffix(".tex").is_file():
                raise ValueError(f"Missing TeX input {part}")
        pdf = paper.with_suffix(".pdf").read_bytes()
        if not pdf.startswith(b"%PDF-") or not pdf.rstrip().endswith(b"%%EOF"):
            raise ValueError(f"Invalid PDF envelope for {paper.name}")
    for script in (ORBIT / "gaps.py", ORBIT / "control.py", SQUARE / "controls.py"):
        subprocess.run([sys.executable, "-B", script.name], cwd=script.parent, check=True)
    print("Source hashes, report inventory, negative controls and finite tests passed.")
    print("This check does not run Lean or certify the manuscript arguments.")


if __name__ == "__main__":
    main()
