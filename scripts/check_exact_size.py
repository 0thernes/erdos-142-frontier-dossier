"""Check the three exact-size studies from any working directory, without network access."""
import argparse
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import re
import subprocess as sp
import sys
import tempfile
import unicodedata

LAB = Path(__file__).resolve().parents[1] / "lab"
PAPERS = {"fourier_direct": "FourierDirect", "boolean_extension": "BooleanExtension",
          "bernoulli_layers": "Layers"}


def require(condition, msg):
    if not condition:
        raise ValueError(msg)


def load_verifier(directory):
    path = LAB / directory / "verify.py"
    spec = importlib.util.spec_from_file_location(directory, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def inventory(folder):
    rows = (folder / "SHA256SUMS").read_text(encoding="utf8").splitlines()
    names = [row.split("  ", 1)[1] for row in rows]
    tracked = sp.check_output(["git", "ls-files", "-z", "--", "."], cwd=folder).decode().split("\0")[:-1]
    require(sorted(names) == sorted(set(tracked) - {"SHA256SUMS"}), f"Incomplete or duplicate entries in {folder}")
    for row, name in zip(rows, names):
        require(row == sha256((folder / name).read_bytes()).hexdigest() + "  " + name, name)


def negative_controls(verifier, directory, expected_count):
    lines = (LAB / directory / "axioms.txt").read_text(encoding="utf8").splitlines()
    require(len(lines) == expected_count, directory)
    def check(data):
        verifier.verify_reports("\n".join(data) if directory == "fourier_direct" else data)
    check(lines)
    for altered in ([], lines[1:], lines + [lines[0]], lines[::-1],
                    [lines[0].replace("propext", "sorryAx"), *lines[1:]]):
        try:
            check(altered)
        except (ValueError, RuntimeError):
            continue
        raise ValueError(f"Altered {directory} transcript accepted")


def inputs(base, outfile, fourier):
    files = fourier.inputs(base)
    require(fourier.inventory(files) == (LAB / "fourier_direct/inputs.sha256").read_text(), "Fourier inputs")
    sources = list(files.values())
    for row in (LAB / "sharp_copies_product/inputs.sha256").read_text().splitlines():
        digest, name = row.split()
        part = ("sharp_copies_product" if name.startswith("Copy") else
                "sharp_copies" if name == "SharpCopies.lean" else "exact_cardinality")
        path = LAB / part / name
        require(sha256(path.read_bytes()).hexdigest() == digest, path)
        sources.append(path)
    sources.extend([LAB / "boolean_extension/BooleanExtension.lean", LAB / "sharp_copies/Window.lean",
                    LAB / "bernoulli_layers/Basis.lean", LAB / "bernoulli_layers/Jacobi.lean"])
    require(len(sources) == len(set(sources)) == 30, "Expected 30 distinct Lean inputs")
    imports = set()
    for source in sources:
        imports.update(re.findall(r"^\s*(?:public\s+)?import\s+(Mathlib\.[\w.]+)", source.read_text(encoding="utf8"), re.M))
    require(imports, "Missing imports")
    outfile.write_text("\n".join(sorted(imports)) + "\n", encoding="utf8")
    print(f"Checked 30 inputs and located {len(imports)} Mathlib imports")


def words(pdf):
    data = sp.check_output(["pdftotext", "-enc", "UTF-8", pdf, "-"]).decode()
    return re.findall("[a-z]{4,}", unicodedata.normalize("NFKD", data.lower()))


def papers():
    from difflib import SequenceMatcher
    for study, stem in PAPERS.items():
        with tempfile.TemporaryDirectory() as tmp:
            for _ in range(2):
                sp.run(["pdflatex", "-halt-on-error", "-no-shell-escape", "-interaction=nonstopmode",
                        "-output-directory", tmp, stem + ".tex"], cwd=LAB / study, check=True)
            log = (Path(tmp) / (stem + ".log")).read_text(encoding="utf8", errors="replace")
            require(not re.search(r"undefined (references|citations)|multiply.defined labels|Overfull \\[hv]box", log, re.I), stem)
            old, new = (words(folder / (stem + ".pdf")) for folder in [LAB / study, Path(tmp)])
            score = SequenceMatcher(None, old, new, autojunk=False).ratio()
            require(len(old) >= 50 and score >= 0.96, f"{stem} prose mismatch {score:.3f}")
            print(f"{stem} normalized prose similarity {score:.3f}. Equations require separate review.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=Path)
    parser.add_argument("--imports", type=Path)
    parser.add_argument("--papers", action="store_true")
    args = parser.parse_args()
    require(bool(args.base) == bool(args.imports), "Supply --base and --imports together")
    for study in PAPERS:
        inventory(LAB / study)
    output = sp.check_output([sys.executable, "-I", "-B", str(LAB / "fourier_direct/finite_check.py")])
    require(json.loads(output) == json.loads((LAB / "fourier_direct/checks.json").read_text()), "Finite counts")
    fourier = load_verifier("fourier_direct")
    negative_controls(fourier, "fourier_direct", 15)
    negative_controls(load_verifier("bernoulli_layers"), "bernoulli_layers", 5)
    print("Three inventories, finite replay and ten negative transcript tests passed.")
    if args.base:
        inputs(args.base, args.imports, fourier)
    if args.papers:
        papers()


if __name__ == "__main__":
    main()
