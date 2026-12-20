"""Reproduce the two Zenodo ZIP comparisons without extracting any files."""
import argparse
import hashlib
import io
from pathlib import Path
import subprocess
from urllib.request import urlopen
import zipfile

ROOT = Path(__file__).resolve().parents[1]
PINS = (
    ("v2.7.0", "25240532", "2a5940823296d92ea611b0e8f6a508f7e348333d",
     "6210410150cc62de74e080c7e84e7fc9fd327c4147a567d5c728f23b1f93a871", 1577),
    ("v2.7.1", "25245776", "cb86854a1da7daf6e359b4128ea9b7623052d193",
     "8a4e59f133af957ae5b0e83e50f4247db2d1c71e592e266a92841655fb9019f8", 1626),
)


def verify(raw: bytes, commit: str, digest: str, expected_count: int) -> None:
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError("Archive SHA-256 mismatch")
    listing = subprocess.check_output(
        ["git", "--no-replace-objects", "ls-tree", "-rz", commit], cwd=ROOT
    )
    expected = {}
    for record in listing.rstrip(b"\0").split(b"\0"):
        fields, name = record.split(b"\t", 1)
        mode, kind, blob = fields.split()
        if kind != b"blob":
            raise ValueError(f"Unexpected non-file at {name!r}")
        expected[name.decode("utf8")] = blob.decode("ascii")
    if len(expected) != expected_count:
        raise ValueError("Git file count mismatch")
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        if archive.comment != commit.encode("ascii"):
            raise ValueError("ZIP commit mismatch")
        prefix = archive.namelist()[0].split("/")[0] + "/"
        for item in archive.infolist():
            if not item.filename.startswith(prefix):
                raise ValueError("Inconsistent ZIP prefix")
            if item.is_dir():
                continue
            name = item.filename[len(prefix):]
            content = archive.read(item)
            header = f"blob {len(content)}\0".encode("ascii")
            oid = hashlib.sha1(header + content, usedforsecurity=False).hexdigest()
            if expected.pop(name, None) != oid:
                raise ValueError(f"Unexpected, duplicate or changed member {name!r}")
    if expected:
        raise ValueError(f"Missing {len(expected)} files")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives", type=Path, nargs="*", help="v2.7.0 ZIP followed by v2.7.1 ZIP")
    args = parser.parse_args()
    if args.archives and len(args.archives) != len(PINS):
        parser.error("Provide both ZIP paths or neither")
    for i, (version, number, commit, digest, count) in enumerate(PINS):
        if args.archives:
            raw = args.archives[i].read_bytes()
        else:
            url = (f"https://zenodo.org/api/records/{number}/files/"
                   f"0thernes/erdos-142-frontier-dossier-{version}.zip/content")
            with urlopen(url, timeout=120) as response:
                raw = response.read(32 * 1024 * 1024)
        verify(raw, commit, digest, count)
        print(f"10.5281/zenodo.{number} {version} {commit} {count} files match")


if __name__ == "__main__":
    main()
