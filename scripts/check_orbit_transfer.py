"""Check pinned studies, finite controls and tamper rejection without compiling Lean."""
import argparse
import hashlib
from pathlib import Path
import re
import runpy
import shutil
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


def page_text(pdf):
    """Use the same extractor for both files and keep page boundaries."""
    if shutil.which("pdftotext"):
        result = subprocess.run(
            ["pdftotext", "-layout", "-enc", "UTF-8", str(pdf), "-"],
            check=True, capture_output=True, encoding="utf8")
        if result.stderr:
            raise ValueError(f"PDF extraction warning for {pdf.name}: {result.stderr}")
        pages = result.stdout.removesuffix("\f").split("\f")
    else:
        import pymupdf
        with pymupdf.open(pdf) as doc:
            pages = [page.get_text() for page in doc]
    if not pages or any(not page.strip() or "??" in page or "\ufffd" in page for page in pages):
        raise ValueError(f"Blank page, unresolved reference or undecodable text in {pdf.name}")
    return pages


def compare_pages(name, published, rebuilt):
    if len(published) != len(rebuilt):
        raise ValueError(f"Page count differs for {name}")
    for number, (left, right) in enumerate(zip(published, rebuilt), start=1):
        if left != right:
            raise ValueError(f"Extracted text differs for {name} on page {number}")


def check_papers(only_cached):
    manuscripts = [ORBIT / "Transfer", ORBIT / "Packing", SQUARE / "Square"]
    publications = []
    for paper in manuscripts:
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            for src in paper.parent.glob("*.tex"):
                shutil.copyfile(src, work / src.name)
            command = ["tectonic", "--keep-logs"]
            if only_cached:
                command.append("--only-cached")
            subprocess.run(command + [paper.name + ".tex"], check=True, cwd=work)
            built = page_text(work / (paper.name + ".pdf"))
            published = page_text(paper.with_suffix(".pdf"))
            compare_pages(paper.name, published, built)
            publications.append(published)
            print(f"{paper.name}: {len(built)} pages matched", flush=True)
    reject(lambda: compare_pages("swapped PDF", publications[0], publications[1]))
    altered = list(publications[0])
    altered[-1] += " changed"
    reject(lambda: compare_pages("altered last page", publications[0], altered))
    print("All three papers matched. Swapped PDF and changed page rejected.")


def main():
    if not __debug__:
        raise RuntimeError("Python optimization disables assertions in finite controls")
    orbit = runpy.run_path(str(ORBIT / "replay.py"))
    square = runpy.run_path(str(SQUARE / "replay.py"))
    files = orbit["sources"](LAB)
    snapshots = orbit["verify_sources"](files)
    sliding = square["check_sources"]()
    shared = set(snapshots) & set(sliding)
    if shared != {LAB / "power_residual" / "Interval.lean"} or any(
        snapshots[p] != sliding[p] for p in shared
    ):
        raise ValueError("Inconsistent shared Interval source")
    snapshots.update(sliding)
    expected = {p for p in files if p.parent == ORBIT} | {SQUARE / "Sliding.lean"}
    actual = {p for d in (ORBIT, SQUARE) for p in d.rglob("*.lean")}
    if expected != actual:
        raise ValueError(f"Unexpected Lean inventory: {expected ^ actual}")
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--imports", action="store_true", help="print verified Mathlib cache targets only")
    mode.add_argument("--papers", action="store_true", help="rebuild and compare all three manuscripts")
    parser.add_argument("--only-cached", action="store_true", help="restrict Tectonic to its local cache")
    args = parser.parse_args()
    if args.only_cached and not args.papers:
        parser.error("--only-cached requires --papers")
    if args.papers:
        check_papers(args.only_cached)
        return
    if args.imports:
        modules = {name for raw in snapshots.values() for name in
                   re.findall(r"^import (Mathlib\.[\w.]+)$", raw.decode("utf-8-sig"), re.M)}
        if not modules:
            raise ValueError("No Mathlib imports found")
        print(" ".join(sorted(modules)))
        return
    reports = (ORBIT / "axioms.txt").read_text(encoding="utf8").splitlines()
    if len(reports) != 69:
        raise ValueError("Expected 69 OrbitTransfer dependency reports")
    offset = 0
    for path in files:
        source = snapshots[path].decode("utf-8-sig")
        count = len(re.findall(r"^#print axioms ", source, re.M))
        orbit["check"](source, reports[offset:offset + count])
        offset += count
    if offset != len(reports):
        raise ValueError("Unmatched dependency reports")
    with tempfile.TemporaryDirectory() as td:
        changed = Path(td) / files[-1].name
        original = snapshots[files[-1]]
        changed.write_bytes(original)
        probe = files[:-1] + [changed]
        captured = orbit["verify_sources"](probe)
        changed.write_bytes(original + b"\n")
        reject(lambda: orbit["verify_sources"](probe))
        stage = Path(td) / "stage"
        stage.mkdir()
        staged = orbit["stage_source"](stage, changed, captured)
        if staged.read_bytes() != original:
            raise RuntimeError("Staged bytes changed after verification")
        rows = (ORBIT / "sources.sha256").read_text(encoding="utf8").splitlines()
        duplicate = Path(td) / "duplicate.sha256"
        duplicate.write_text("\n".join(rows + rows[:1]), encoding="utf8")
        reject(lambda: orbit["verify_sources"](files, duplicate))
        reject(lambda: orbit["verify_sources"](files[:-1] + files[:1]))
        print("Post-verification edit, duplicate pin and duplicate source controls passed.")
    # Use the real two-declaration module so the intended defect is the
    # only difference between a passing and a rejected transcript.
    interval = snapshots[LAB / "power_residual" / "Interval.lean"].decode("utf-8-sig")
    good = reports[:2]
    orbit["check"](interval, good)
    for old, new in (
        ("Defect142.almost", "Other.almost"),
        ("Classical.choice", "propext"),
        ("Classical.choice, ", ""),
        ("Quot.sound", "sorryAx"),
    ):
        first = good[0].replace(old, new)
        if first == good[0]:
            raise RuntimeError("Ineffective negative control for " + old)
        reject(lambda: orbit["check"](interval, [first, good[1]]))
    reject(lambda: orbit["check"](interval, good[::-1]))
    reject(lambda: orbit["check"](interval, good[:1]))
    reject(lambda: orbit["check"](interval, good + good[:1]))
    print("Rejected namespace, duplicate axiom, missing axiom, sorryAx, order and length changes.")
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
