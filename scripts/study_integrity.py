"""Bind each study manifest to the full tracked file list, including new files."""
from hashlib import sha1, sha256
from pathlib import Path
import argparse
import subprocess

ROOT = Path(__file__).resolve().parents[1]
STUDIES = ("prime_thresholds", "wide_windows", "real_windows")


def manifests(name, files):
    """Return the exact expected manifests for relative POSIX names and file bytes."""
    if name not in STUDIES:
        raise ValueError(name)
    if not files or "README.md" not in files:
        raise ValueError(f"Incomplete checkout of {name}")
    if any(set(key) & set("\n\r\\") for key in files):
        raise ValueError("Unsupported file name")

    def sums(items):
        return "".join(f"{sha256(items[k]).hexdigest()}  {k}\n" for k in sorted(items)).encode()

    if name != "prime_thresholds":
        return {"SHA256SUMS.txt": sums({k: v for k, v in files.items() if k != "SHA256SUMS.txt"})}
    payload = {k: v for k, v in files.items() if k not in ("SWHIDS.txt", "SHA256SUMS")}
    ids = []
    for path, data in sorted(payload.items()):
        object_id = sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        ids.append(f"swh:1:cnt:{object_id}  {path}\n")
    index = "".join(ids).encode()
    return {"SWHIDS.txt": index, "SHA256SUMS": sums({**payload, "SWHIDS.txt": index})}


def check(name, files):
    expected = manifests(name, files)
    for path, data in expected.items():
        if files.get(path) != data:
            raise ValueError(f"Stale or incomplete lab/{name}/{path}")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true", help="Stage new paths first. Review all changes.")
    p.add_argument("--study", choices=STUDIES, action="append")
    args = p.parse_args()
    for name in (args.study or STUDIES):
        folder = ROOT / "lab" / name
        paths = subprocess.check_output(["git", "ls-files", "-z", "--", "."], cwd=folder)
        files = {}
        for key in paths.decode("utf-8").split("\0")[:-1]:
            file = folder / key
            if key in files or file.is_symlink() or not file.is_file():
                raise ValueError(f"Expected one tracked regular file at {name}/{key}")
            files[key] = file.read_bytes()
        if args.write:
            for path, data in manifests(name, files).items():
                (folder / path).write_bytes(data)
            print(f"Updated {name}. Stage the manifests and run again without --write.")
        else:
            check(name, files)
            print(f"Verified {len(files)} tracked paths in {name} (including manifests).")


if __name__ == "__main__":
    main()
