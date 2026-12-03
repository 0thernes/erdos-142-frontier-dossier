#!/usr/bin/env python3
'''Self-audit erdos-142-frontier-dossier against Build Standard for LLMs v1.2.0 & Playbook v1.3.'''

from __future__ import annotations

import fnmatch
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent

FLAGS = {
    "always": True,
    "public": True,
    "visual": True,
    "native": True,
    "concurrent": True,
    "numeric": True,
    "experimental": True,
    "formal": True,
    "package": False,
    "ui": False,
    "ai": False,
    "personal_data": False,
    "service": False,
    "deployed": False,
    "api": False,
    "perf": False,
    "ml": False,
}

CHECKS = [
    ("A01", "always", "grep:README.md:^[A-Za-z0-9#]", "README with one-line purpose"),
    ("A02", "public", r"grep:README.md:(shields\.io|badge\.svg)", "Badge ribbon"),
    ("A03", "always", r"grep:README.md:^#+ .*(quickstart|quick start|getting started|install)", "Quickstart"),
    ("A04", "always", r"grep:README.md:^#+ .*(usage|examples)", "Usage examples"),
    ("A05", "visual", r"grep:README.md:!\[", "Demo media"),
    ("A06", "always", "file:LICENSE", "LICENSE"),
    ("A07", "always", r"grep:CHANGELOG.md:^## ", "CHANGELOG"),
    ("A08", "always", "file:VERSION", "Single version source"),
    ("A09", "always", "file:sat/test_sat_lrat.py", "Automated tests"),
    ("A10", "always", "file:.github/workflows/ci.yml", "Informational CI"),
    ("A11", "always", r"grep:.github/workflows/*.yml:tags:", "Tag release CI trigger"),
    ("A12", "always", "file:.gitignore", ".gitignore"),
    ("A13", "always", "all:.gitattributes&.editorconfig", ".gitattributes and .editorconfig"),
    ("A14", "public", "file:CONTRIBUTING.md", "CONTRIBUTING.md"),
    ("A15", "public", "file:CODE_OF_CONDUCT.md", "CODE_OF_CONDUCT.md"),
    ("A16", "public", "file:SECURITY.md", "SECURITY.md"),
    ("A17", "public", "file:SUPPORT.md", "SUPPORT.md"),
    ("A18", "public", "file:.github/ISSUE_TEMPLATE/bug_report.yml", "Issue templates"),
    ("A20", "always", "file:docs/ARCHITECTURE.md", "Architecture doc"),
    ("A21", "always", "file:docs/adr/0001-zero-mathlib-lean-kernel-trust-boundary.md", "ADRs"),
    ("A22", "public", "file:CITATION.cff", "CITATION.cff"),
    ("A25", "always", r"grep:.github/workflows/*.yml:(windows-latest|macos-latest)", "Cross-platform CI"),
    ("A26", "public", "file:docs/media/social-preview.png", "Social preview image"),
    ("A29", "always", "file:ROADMAP.md", "ROADMAP.md"),
    ("A30", "public", r"grep:.github/labels.yml:name: *blindspot", "Finding-class labels"),
    ("A31", "always", "file:justfile", "Task runner"),
    ("A32", "always", "all:AGENTS.md&CLAUDE.md&GEMINI.md&llms.txt&.cursor/rules/build-standard.mdc", "Agent entry points"),
    ("A33", "always", "all:.env.example&docs/configuration.md", "Environment & configuration"),
    ("A35", "always", r"grep:docs/operations.md:(mirror|bundle)", "Offsite mirror & backup"),
    ("A39", "always", "file:THIRD_PARTY_NOTICES.md", "Third-party licensing"),
    ("A42", "public", r"grep:README.md:(status:|repostatus)", "Maintenance status"),
    ("A44", "always", "all:docs/faq.md&docs/glossary.md", "FAQ and glossary"),
    ("B01", "always", r"grep:justfile:^reproduce", "Reproducible build command"),
    ("B02", "always", "file:lean/lean-toolchain", "Pinned toolchain"),
    ("B04", "always", "file:CLAIMS.md", "CLAIMS.md ledger"),
    ("B10", "always", r"grep:lab/test_property_metamorphic_mutation.py:hypothesis", "Property-based tests"),
    ("B13", "always", r"grep:lab/test_property_metamorphic_mutation.py:mutant", "Mutation tests"),
    ("B16", "native", r"grep:.github/workflows/*.yml:(fsanitize|forbid\(unsafe_code\)|-D warnings)", "Sanitizers / safety checks"),
    ("B17", "always", r"grep:.github/workflows/*.yml:(clippy|py_compile|ruff)", "Static analysis"),
    ("B18", "always", r"grep:.github/workflows/*.yml:(--wfail|-D warnings|-Wall)", "Strict type / compiler checks"),
    ("B22", "formal", "dir:lean", "Formal specification and proof"),
    ("B32", "experimental", "file:PREREGISTRATION.md", "Pre-registration"),
    ("B35", "always", r"grep:.github/workflows/*.yml:(audit|SHA256SUMS|sha256sum)", "Integrity / security scan"),
    ("B36", "always", "file:docs/threat-model.md", "Threat model"),
    ("B37", "always", r"grep:.github/workflows/*.yml:SHA256SUMS", "Release checksums"),
    ("B38", "always", r"grep:.github/workflows/*.yml:attest-build-provenance", "Build provenance attestation"),
    ("B39", "experimental", "file:data/MANIFEST.sha256", "Data checksums"),
    ("B40", "always", "file:docs/run-log.md", "Audit trail"),
    ("B41", "always", "file:LIMITATIONS.md", "Limitations & real-vs-metaphor"),
    ("B42", "always", r"grep:CLAIMS.md:(refut|falsif)", "Falsification criteria"),
    ("B43", "always", "file:REPLICATION.md", "Replication protocol"),
    ("B44", "public", r"grep:REPLICATION.md:^\| *[0-9]{4}-", "Independent replication table"),
    ("B45", "always", "file:docs/reviews/red-team-10-pass-review.md", "10-pass red-team review"),
    ("P01", "always", "file:ERRATA.md", "Playbook v1.3 canonical ERRATA.md"),
    ("P02", "always", "file:docs/STATEMENT_FIDELITY.md", "Playbook v1.3 Statement-Fidelity & Non-Vacuity Audit"),
    ("P03", "always", "file:docs/LITERATURE_SEARCH_LOG.md", "Playbook v1.3 Dated Literature Search Log"),
    ("P04", "always", "file:docs/LEGAL_AND_EXPORT_SCREEN.md", "Playbook v1.3 Legal & Export-Control Self-Screen"),
    ("P05", "always", "file:docs/BUILD_STANDARD_AUDIT.md", "Complete 73-item Build Standard Compliance Matrix"),
    ("P06", "always", "file:scripts/lint_math_prose.py", "Automated Math Prose, Notation & Table-Pipe Linter"),
    ("P07", "always", "file:paper/NEON4_ERDOS142_WHITE_PAPER_AMS.pdf", "Compiled Zero-Overfull AMS-LaTeX Preprint PDF"),
]

import subprocess
try:
    all_files = subprocess.check_output(["git", "-C", str(ROOT), "ls-files"], text=True).splitlines()
except Exception:
    all_files = [
        p.relative_to(ROOT).as_posix()
        for p in ROOT.rglob("*")
        if p.is_file()
        and not p.relative_to(ROOT).as_posix().startswith((".git/", "lean/.lake/"))
    ]
file_set = set(all_files)

failed = []
passed = 0
for cid, cond, rule, title in CHECKS:
    if not FLAGS.get(cond, False):
        continue
    ok = False
    if rule.startswith("file:"):
        ok = rule[5:] in file_set
    elif rule.startswith("dir:"):
        ok = (ROOT / rule[4:]).is_dir()
    elif rule.startswith("all:"):
        ok = all(x in file_set for x in rule[4:].split("&"))
    elif rule.startswith("grep:"):
        _, glob_pat, regex = rule.split(":", 2)
        rx = re.compile(regex, re.IGNORECASE | re.MULTILINE)
        for f in all_files:
            if fnmatch.fnmatch(f, glob_pat):
                txt = (ROOT / f).read_text(encoding="utf-8", errors="ignore")
                if rx.search(txt):
                    ok = True
                    break
    if ok:
        passed += 1
    else:
        failed.append((cid, title, rule))

total = passed + len(failed)
print(f"Build Standard v1.2.0 + Playbook v1.3 Audit: {passed}/{total} ({100.0 * passed / total:.1f}%)")
for cid, title, rule in failed:
    print(f"  FAIL [{cid}] {title} ({rule})")
sys.exit(0 if not failed else 1)
