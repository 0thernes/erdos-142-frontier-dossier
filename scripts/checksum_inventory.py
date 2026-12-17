"""Compare the full set of tracked files to CHECKSUMS.sha256 or refresh the list."""
import argparse
import hashlib
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "CHECKSUMS.sha256"


def inventory() -> bytes:
    paths = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT)
    names = paths.decode("utf-8").split("\0")[:-1]
    if len(set(names)) != len(names):
        raise ValueError("Resolve unmerged Git paths first.")
    rows = []
    for name in sorted(names):
        if name == MANIFEST.name:
            continue
        if any(c in name for c in "\r\n\\"):
            raise ValueError(f"Unsupported checksum path {name!r}")
        path = ROOT / name
        if path.is_symlink() or not path.is_file():
            raise ValueError(f"Expected a regular tracked file at {name!r}")
        with path.open("rb") as stream:
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
        rows.append(f"{digest}  {name}\n")
    return "".join(rows).encode("utf-8")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    expected = inventory()
    if args.write:
        MANIFEST.write_bytes(expected)
    elif not MANIFEST.exists() or MANIFEST.read_bytes() != expected:
        raise SystemExit("CHECKSUMS.sha256 does not match the tracked files. Review the changes before refreshing it.")
    print(f"CHECKSUMS.sha256 covers {len(expected.splitlines())} tracked files.")


if __name__ == "__main__":
    main()
