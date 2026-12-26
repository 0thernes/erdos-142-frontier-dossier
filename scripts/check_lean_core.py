"""Verify the published axiom ledger and the specific failed 17-site certificate."""

from pathlib import Path
import json
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(
    r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])"
)
NEGATIVE = (
    "NegativeTamperTest.lean:12:2: error: Tactic `decide` proved that the proposition "
    "Neon4Erdos142.checkSatCertBool 17 Neon4Erdos142.satWitness16 "
    "Neon4Erdos142.cert16 = true is false"
)


def check(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def dependencies(text: str) -> dict[str, set[str]]:
    result = {}
    for line in text.splitlines():
        if not line.strip():
            continue
        match = REPORT.fullmatch(line.strip())
        if not match:
            raise ValueError(f"Unexpected axiom report line: {line!r}")
        name, raw = match.groups()
        check(name not in result, f"Repeated axiom report for {name}")
        axioms = raw.split(", ") if raw else []
        check(len(axioms) == len(set(axioms)), f"Repeated axiom for {name}")
        extra = set(axioms) - ALLOWED
        check(not extra, f"Unapproved axioms for {name}: {sorted(extra)}")
        result[name] = set(axioms)
    return result


def check_negative(exit_code: int, output: str) -> None:
    check(exit_code == 1 and " ".join(output.split()) == NEGATIVE,
          f"Expected only the 17-site decide rejection, got exit {exit_code}:\n{output}")


def verify_reports(source: str, claims: str, observed: str) -> None:
    names = re.findall(r"^#print axioms (\S+)$", source, re.MULTILINE)
    check(len(names) == len(set(names)) == 132, "Expected 132 distinct axiom queries")
    ledger = dependencies(claims)
    actual = dependencies(observed)
    for label, result in (("ledger", ledger), ("Lean", actual)):
        check(set(result) == set(names),
              f"Queries and {label} differ: {sorted(set(result) ^ set(names))}")
    changed = [name for name in names if ledger[name] != actual[name]]
    check(not changed, f"Changed dependencies: {changed}")
    free = sum("Classical.choice" not in deps for deps in actual.values())
    check(free == 51, f"Expected 51 declarations without Classical.choice, got {free}")


def published_report() -> str:
    claims = (ROOT / "CLAIMS.md").read_text(encoding="utf-8")
    _, found, section = claims.partition("## Verbatim Lean 4.35.0 `#print axioms` Output")
    report = re.search(r"^```text\n(.*?)^```$", section, re.MULTILINE | re.DOTALL)
    if not found or report is None:
        raise ValueError("Missing verbatim report in CLAIMS.md")
    return report[1]


def run_lean(filename: str) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(
        ["lake", "env", "lean", filename], cwd=LEAN, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, encoding="utf-8",
    )
    print(proc.stdout, end="", flush=True)
    return proc


def check_compiler(result: subprocess.CompletedProcess[str]) -> None:
    """Catch toolchain overrides even when the local pin is unchanged."""
    expected = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
    check(result.returncode == 0 and result.stdout.strip() == expected,
          f"Expected Lean 4.35.0 revision {expected}, got {result.stdout!r}")


def verify_core() -> None:
    check((LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.35.0",
          "Review the ledger before changing the core toolchain")
    manifest = json.loads((LEAN / "lake-manifest.json").read_text(encoding="utf-8"))
    check(manifest["packages"] == [], "Unexpected package in the core Lake manifest")
    modules = {p.stem for p in (LEAN / "Neon4Erdos142").glob("*.lean")}
    root = (LEAN / "Neon4Erdos142.lean").read_text(encoding="utf-8")
    expected = {f"import Neon4Erdos142.{name}" for name in modules}
    check(len(modules) == 24 and set(root.splitlines()) == expected,
          "The core entry point must import the 24 source modules")


def main() -> None:
    verify_core()
    check_compiler(run_lean("--githash"))
    subprocess.run(["lake", "build", "--wfail"], cwd=LEAN, check=True)
    source = (LEAN / "VerifyAxioms.lean").read_text(encoding="utf-8")
    proc = run_lean("VerifyAxioms.lean")
    proc.check_returncode()
    verify_reports(source, published_report(), proc.stdout)
    print("Matched 132 named reports, including 51 without Classical.choice.", flush=True)
    subprocess.run(["lake", "env", "leanchecker", "Neon4Erdos142"], cwd=LEAN, check=True)
    proc = run_lean("NegativeTamperTest.lean")
    check_negative(proc.returncode, proc.stdout)
    print("Lean rejected the 17-site saturation assertion with the expected diagnostic.")


if __name__ == "__main__":
    main()
