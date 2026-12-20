#!/usr/bin/env python3
"""Regression tests for the Zenodo and citation release-metadata check."""

from __future__ import annotations

import importlib.util
import json
import pathlib
import shutil
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
SPEC = importlib.util.spec_from_file_location(
    "check_release_metadata",
    ROOT / "scripts" / "check_release_metadata.py",
)
assert SPEC is not None and SPEC.loader is not None
CHECK = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(CHECK)

TITLE = "Erdős #142 Frontier Dossier — constructions, stability and verification"


def _cff(version: str = "2.6.0", extra_ident: str = "") -> str:
    return (
        "cff-version: 1.2.0\n"
        f'title: "{TITLE}"\n'
        f'version: "{version}"\n'
        'keywords:\n'
        '  - "Erdos problem 142"\n'
        f"{extra_ident}"
        "authors:\n"
        "  - family-names: Donahue\n"
        '    affiliation: "Independent Researcher, Spokane, WA, USA"\n'
        '    orcid: "https://orcid.org/0009-0006-8168-9648"\n'
    )


def _zenodo(**overrides) -> dict:
    data = {
        "title": TITLE,
        "upload_type": "software",
        "description": "Research software for Erdős problem 142. The asymptotic formula remains open.",
        "creators": [{
            "name": "Donahue, Alexander Stephen",
            "affiliation": "Independent Researcher, Spokane, WA, USA",
            "orcid": "0009-0006-8168-9648",
        }],
        "license": "Apache-2.0",
        "access_right": "open",
        "language": "eng",
        "keywords": ["Erdos problem 142"],
        "notes": "The Zenodo version of a GitHub release is the release tag.",
    }
    data.update(overrides)
    return data


def _tree(zenodo: dict, cff: str, version: str = "2.6.0") -> pathlib.Path:
    directory = pathlib.Path(tempfile.mkdtemp())
    (directory / ".zenodo.json").write_text(
        json.dumps(zenodo), encoding="utf-8", newline="\n"
    )
    (directory / "CITATION.cff").write_text(cff, encoding="utf-8", newline="\n")
    (directory / "VERSION").write_text(version + "\n", encoding="utf-8", newline="\n")
    return directory


class ReleaseMetadataTest(unittest.TestCase):
    def test_repository_passes_without_a_tag(self) -> None:
        self.assertEqual(CHECK.check_tree(ROOT), [])

    def test_repository_matches_the_current_dossier_tag(self) -> None:
        version = (ROOT / "VERSION").read_text(encoding="utf-8").strip()
        self.assertEqual(CHECK.check_tree(ROOT, "v" + version), [])

    def test_release_doi_is_specific_to_commit_and_date(self) -> None:
        pin = (
            'doi: "10.5281/zenodo.25240532"\n'
            'commit: "2a5940823296d92ea611b0e8f6a508f7e348333d"\n'
            'date-released: "2026-12-15"\n'
        )
        ids = (
            'identifiers:\n'
            '  - type: doi\n    value: "10.5281/zenodo.25120448"\n    description: "Archive v2.2.0"\n'
            '  - type: doi\n    value: "10.5281/zenodo.25120975"\n    description: "Archive v2.3.0"\n'
            '  - type: doi\n    value: "10.5281/zenodo.24851291"\n    description: "Concept DOI"\n'
        )
        original = _cff("2.7.0", pin + ids)
        examples = (
            ("25240532", "25245776", "expected doi"),
            ("25240532", "24851291", "expected doi"),
            ("25240532", "25122942", "expected doi"),
            ("2a594082", "cb86854a", "expected commit"),
            ("2026-12-15", "2026-12-16", "expected date-released"),
            (pin, "", "expected doi"),
            (pin, pin + pin, "single quoted doi"),
            ("v2.3.0", "v2.7.0", "incorrect historical tag"),
            ("v2.3.0", "v2.3.0, the last release whose version matches", "recency"),
            ("Concept DOI", "Concept DOI v2.3.0", "concept DOI"),
            ("25120448", "25120975", "duplicate DOI"),
            ("25120448", "25240532", "second DOI"),
            ("    value:", "    value :", "unexpected identifier format"),
            (ids, ids + ids, "missing historical"),
        )
        tree = _tree(_zenodo(), original, "2.7.0")
        self.addCleanup(shutil.rmtree, tree)
        self.assertEqual(CHECK.check_tree(tree), [])
        for old, new, diagnosis in examples:
            with self.subTest(change=new):
                (tree / "CITATION.cff").write_text(
                    original.replace(old, new, 1), encoding="utf-8", newline="\n"
                )
                self.assertTrue(any(diagnosis in e for e in CHECK.check_tree(tree)))

    def test_next_release_cannot_reuse_doi(self) -> None:
        tree = _tree(_zenodo(), _cff("3.0.0", 'doi: "10.5281/zenodo.25240532"\n'), "3.0.0")
        self.addCleanup(shutil.rmtree, tree)
        self.assertTrue(any("remove previous" in e for e in CHECK.check_tree(tree)))
        (tree / "CITATION.cff").write_text(_cff("3.0.0"), encoding="utf-8", newline="\n")
        self.assertEqual(CHECK.check_tree(tree), [])

    def test_zenodo_template_excludes_release_specific_fields(self) -> None:
        for field in ("doi", "publication_date"):
            with self.subTest(field=field):
                tree = _tree(_zenodo(**{field: "stale"}), _cff())
                self.addCleanup(shutil.rmtree, tree)
                self.assertTrue(any("remove the " + field in e for e in CHECK.check_tree(tree)))

    def test_study_tag_does_not_have_to_match_version(self) -> None:
        self.assertEqual(CHECK.check_tree(ROOT, "strict-growth-v1.0.0"), [])

    def test_dossier_tag_must_match_version(self) -> None:
        errors = CHECK.check_tree(ROOT, "v9.9.9")
        self.assertTrue(any("v9.9.9" in error for error in errors))

    def test_hardcoded_version_is_rejected(self) -> None:
        root = _tree(_zenodo(version="2.3.0"), _cff())
        errors = CHECK.check_tree(root)
        self.assertTrue(any("remove the version field" in error for error in errors))

    def test_release_sentence_is_rejected_but_toolchain_is_not(self) -> None:
        stale = _tree(
            _zenodo(description="Version 2.3.0 adds a power residual. Lean 4.35.0 remains pinned."),
            _cff(),
        )
        self.assertTrue(any("names a release version" in error for error in CHECK.check_tree(stale)))
        current = _tree(
            _zenodo(description="The Lean 4.35.0 core remains separate. The asymptotic formula remains open."),
            _cff(),
        )
        self.assertEqual(CHECK.check_tree(current), [])

    def test_mislabeled_doi_is_rejected(self) -> None:
        ident = (
            "identifiers:\n"
            "  - type: doi\n"
            '    value: "10.5281/zenodo.25122942"\n'
            '    description: "Zenodo record for v2.6.0"\n'
        )
        errors = CHECK.check_tree(_tree(_zenodo(), _cff(extra_ident=ident)))
        self.assertTrue(any("25122942" in error for error in errors))

    def test_citation_version_must_match_version_file(self) -> None:
        errors = CHECK.check_tree(_tree(_zenodo(), _cff(version="2.3.0"), version="2.6.0"))
        self.assertTrue(any("does not match VERSION" in error for error in errors))


if __name__ == "__main__":
    unittest.main()
