"""Check the six imported sources and replay the four interface theorems."""
from pathlib import Path
import argparse
import hashlib
import os
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"
MODULES = "Gap Selection Persistence Endpoint Consequence PersistentGap Agreement".split()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path)
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    sources = {}
    for row in (HERE / "sources.sha256").read_text(encoding="utf8").splitlines():
        digest, path = row.split("  ", 1)
        source = HERE / path
        data = source.read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise SystemExit(f"Source drift: {path}")
        sources[source.stem] = data
    if set(sources) != set(MODULES):
        raise SystemExit("Missing or unexpected module")
    print("Verified seven Lean source hashes")
    if args.mathlib is None:
        print("Pass --mathlib to compile and audit the four theorems.")
        return
    lib = args.mathlib.resolve()
    def git(*a):
        return subprocess.check_output(["git", *a], cwd=lib, encoding="utf8").strip()
    if git("rev-parse", "HEAD") != PIN or git("status", "--porcelain", "--untracked-files=no"):
        raise SystemExit("Expected a clean Mathlib checkout at " + PIN)
    version = subprocess.check_output([args.lean, "--version"], cwd=lib, encoding="utf8")
    if not re.search(r"version 4\.35\.0\b", version):
        raise SystemExit(version)
    with tempfile.TemporaryDirectory(dir=HERE) as work:
        deps = [lib] + sorted(p for p in (lib / ".lake/packages").iterdir() if p.is_dir())
        paths = [work] + [str(p / ".lake/build/lib/lean") for p in deps]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths), LEAN_NUM_THREADS="1",
                   TMP=work, TEMP=work)
        for module in MODULES:
            path = Path(work) / (module + ".lean")
            path.write_bytes(sources[module])
            proc = subprocess.run([args.lean, "-j1", "-o", module + ".olean", path.name],
                                  cwd=work, env=env, encoding="utf8",
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if proc.returncode or re.search(r"(?mi)\b(warning|error):", proc.stdout):
                raise SystemExit(module + "\n" + proc.stdout)
            print("Built", module, flush=True)
        out = proc.stdout.strip()
        if out != (HERE / "axioms.txt").read_text(encoding="utf8").strip():
            raise SystemExit("Audit transcript drift\n" + out)
        names = re.findall(r"^theorem (\w+)", sources["Agreement"].decode(), re.M)
        if len(names) != 4:
            raise SystemExit("Expected four theorems")
        for name in names:
            m = re.search("'Adjacent\\." + name + r"' depends on axioms: \[([^\]]+)\]", out)
            if not m or set(m[1].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
                raise SystemExit("Unexpected dependencies for " + name)
        print(out)
        print("PASS four interface theorems")


if __name__ == "__main__":
    main()
