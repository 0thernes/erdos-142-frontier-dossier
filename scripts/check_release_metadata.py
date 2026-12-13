#!/usr/bin/env python3
"""Reject Zenodo metadata that would mislabel a later GitHub release.

Zenodo's GitHub integration starts from the release tag
(``invenio_rdm_records.services.github.metadata.RDMReleaseMetadata.default_metadata``
sets ``version`` to ``tag_name``). If ``.zenodo.json`` exists,
``zenodo_rdm.github.release.ZenodoGithubRelease`` copies that file over the
defaults and does not read ``CITATION.cff``. The legacy schema leaves
``version`` unset when the key is absent, so omitting it keeps the tag.
A present ``version`` replaces the tag for every release cut from that
commit, including study tags.

Releases published on 12 December 2026 after v2.3.0 were archived as
version 2.3.0 for that reason. Their version DOIs must not be cited as the
current dossier until the Zenodo labels themselves are corrected.
"""

from __future__ import annotations

import json
import os
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# GitHub tags whose Zenodo records display version 2.3.0.
MISLABELED_VERSION_DOIS = frozenset({
    "10.5281/zenodo.25122848",  # strict-growth-v1.0.0
    "10.5281/zenodo.25122901",  # sp34-v1.0.0
    "10.5281/zenodo.25122942",  # v2.6.0
    "10.5281/zenodo.25122950",  # v2.5.1
    "10.5281/zenodo.25122978",  # sp34-comparisons-v1.0.0
    "10.5281/zenodo.25122988",  # interval-studies-v1.0.0
    "10.5281/zenodo.25122993",  # tower-and-chords-v1.0.0
})

DOSSIER_TAG = re.compile(r"^v(\d+\.\d+\.\d+)$")
RELEASE_PROSE = re.compile(r"(?i)\bversion\s+v?\d+\.\d+\.\d+\b")
SEMVER = re.compile(r"v?(\d+\.\d+\.\d+)")
CFF_SCALAR = re.compile(r'^{key}:\s*"(.*)"\s*$', re.M)
CFF_IDENT = re.compile(
    r'^[ ]*- type: (\S+)\n[ ]+value: "([^"]+)"\n[ ]+description: "([^"]*)"',
    re.M,
)
CFF_KEYWORDS = re.compile(r'^keywords:\n((?:  - ".*"\n)+)', re.M)
AFFILIATION = "Independent Researcher, Spokane, WA, USA"
ORCID = "0009-0006-8168-9648"
AUTHOR = "Donahue, Alexander Stephen"


def _scalar(text: str, key: str, path: str, errors: list[str]) -> str | None:
    match = CFF_SCALAR.pattern.format(key=re.escape(key))
    found = re.search(match, text, re.M)
    if not found:
        errors.append(f"{path}: missing quoted {key} field")
        return None
    return found.group(1)


def _keywords(text: str, errors: list[str]) -> list[str] | None:
    match = CFF_KEYWORDS.search(text)
    if not match:
        errors.append("CITATION.cff: missing keywords list")
        return None
    return re.findall(r'^  - "(.*)"$', match.group(1), re.M)


def check_tree(root: Path, tag: str | None = None) -> list[str]:
    """Return human-readable failures. An empty list means the tree passes."""
    errors: list[str] = []
    zenodo_path = root / ".zenodo.json"
    cff_path = root / "CITATION.cff"
    version_path = root / "VERSION"

    for path in (zenodo_path, cff_path, version_path):
        if not path.is_file():
            errors.append(f"missing {path.name}")
    if errors:
        return errors

    for path in (zenodo_path, cff_path, version_path):
        raw = path.read_bytes()
        if b"\r" in raw:
            errors.append(f"{path.name}: CRLF line ending")
        if b"0thernes LLC" in raw:
            errors.append(f"{path.name}: forbidden affiliation '0thernes LLC'")

    version = version_path.read_text(encoding="utf-8").strip()
    if not re.fullmatch(r"\d+\.\d+\.\d+", version):
        errors.append(f"VERSION: expected X.Y.Z, found {version!r}")

    cff = cff_path.read_text(encoding="utf-8")
    cff_version = _scalar(cff, "version", "CITATION.cff", errors)
    cff_title = _scalar(cff, "title", "CITATION.cff", errors)
    cff_keywords = _keywords(cff, errors)
    if cff_version is not None and cff_version != version:
        errors.append(
            f"CITATION.cff version {cff_version} does not match VERSION {version}"
        )
    if AFFILIATION not in cff or ORCID not in cff:
        errors.append("CITATION.cff: author affiliation or ORCID does not match the dossier")

    for kind, value, description in CFF_IDENT.findall(cff):
        if kind != "doi":
            continue
        if value in MISLABELED_VERSION_DOIS:
            errors.append(
                f"CITATION.cff cites {value}, a 12 December 2026 deposit whose "
                "Zenodo version label is 2.3.0. List it in ERRATA.md, not as a "
                "citation identifier, until that label is corrected on Zenodo."
            )
        if cff_version is not None:
            for found in SEMVER.findall(description):
                if found == cff_version:
                    errors.append(
                        f"CITATION.cff describes {value} with version {cff_version}. "
                        "That DOI is not a Zenodo version DOI for the current dossier."
                    )

    try:
        zenodo = json.loads(zenodo_path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        return errors + [f".zenodo.json: {exc}"]
    if not isinstance(zenodo, dict):
        return errors + [".zenodo.json: expected a JSON object"]

    if "version" in zenodo:
        errors.append(
            ".zenodo.json: remove the version field. Zenodo copies it over the "
            f"GitHub release tag (found {zenodo.get('version')!r})."
        )
    for key in ("title", "description", "notes"):
        text = zenodo.get(key)
        if not isinstance(text, str) or not text.strip():
            errors.append(f".zenodo.json: missing {key}")
            continue
        if RELEASE_PROSE.search(text):
            errors.append(
                f".zenodo.json {key} names a release version. "
                "That sentence is copied onto every later GitHub release."
            )
    if cff_title is not None and zenodo.get("title") != cff_title:
        errors.append(
            ".zenodo.json title does not match CITATION.cff title. "
            "Zenodo ignores CITATION.cff when .zenodo.json is present."
        )
    if zenodo.get("upload_type") != "software":
        errors.append(".zenodo.json: upload_type must be software")
    if zenodo.get("license") != "Apache-2.0":
        errors.append(".zenodo.json: license must be Apache-2.0")
    if zenodo.get("access_right") != "open":
        errors.append(".zenodo.json: access_right must be open")
    creators = zenodo.get("creators")
    if not isinstance(creators, list) or not creators:
        errors.append(".zenodo.json: creators must be a non-empty list")
    else:
        creator = creators[0]
        if creator.get("name") != AUTHOR:
            errors.append(".zenodo.json: creator name does not match the dossier")
        if creator.get("affiliation") != AFFILIATION:
            errors.append(".zenodo.json: creator affiliation does not match the dossier")
        if creator.get("orcid") != ORCID:
            errors.append(".zenodo.json: creator ORCID does not match the dossier")
    keywords = zenodo.get("keywords")
    if not isinstance(keywords, list) or not all(isinstance(item, str) for item in keywords):
        errors.append(".zenodo.json: keywords must be a list of strings")
    elif cff_keywords is not None and keywords != cff_keywords:
        errors.append(
            ".zenodo.json keywords differ from CITATION.cff. "
            "Zenodo uses the .zenodo.json list and ignores CITATION.cff."
        )

    if tag and (match := DOSSIER_TAG.fullmatch(tag)):
        expected = match.group(1)
        if version != expected:
            errors.append(
                f"tag {tag} does not match VERSION {version}. "
                "Bump VERSION and CITATION.cff before publishing a dossier release."
            )
    return errors


def main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    tag = args[0] if args else os.environ.get("RELEASE_TAG") or None
    if tag == "":
        tag = None
    errors = check_tree(ROOT, tag)
    if errors:
        print("Release metadata check failed:", file=sys.stderr)
        for error in errors:
            print(f"  {error}", file=sys.stderr)
        return 1
    where = f" for tag {tag}" if tag else ""
    print(f"Release metadata check passed{where}.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
