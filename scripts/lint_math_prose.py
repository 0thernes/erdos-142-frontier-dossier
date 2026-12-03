#!/usr/bin/env python3
'''Automated Mathematical English, AMS Notation, Typography & Markdown Table-Pipe Linter.'''

from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent

HYPE_RX = re.compile(
    r"\b(breakthrough|breakthroughs|nuclear|insane|crushed|destroyed|shocking|mind-blowing|revolutionary|groundbreaking)\b",
    re.IGNORECASE,
)
BRITISH_RX = re.compile(
    r"\b(formalisation|formalisations|formalised|formalising|renormalisation|renormalised|colour|colours|behaviour|behaviours|minimise|maximise|generalise|characterise|optimise|normalise)\b",
    re.IGNORECASE,
)
STALE_RX = re.compile(r"0thernes LLC|neon4-dossier/")


def lint_markdown_paper(path: pathlib.Path) -> list[str]:
    errs: list[str] = []
    lines = path.read_text(encoding="utf-8").splitlines()
    in_code = False
    for idx, ln in enumerate(lines, 1):
        if ln.strip().startswith("```"):
            in_code = not in_code
            continue
        if in_code:
            continue
        clean = re.sub(r"`[^`]*`", "", ln)
        # 1. No raw .. inside $...$ math spans
        for m in re.finditer(r"\$[^$\n]+\$", clean):
            span = m.group(0)
            if re.search(r"\d\.\.\d", span):
                errs.append(f"{path.name}:{idx}: raw '..' inside math span: {span}")
            if re.search(r"\\ln\b", span):
                errs.append(f"{path.name}:{idx}: stray \\ln (use \\log per §1 convention): {span}")
            if re.search(r"\bZ_\d+\b", span):
                errs.append(f"{path.name}:{idx}: bare Z_m inside math span (use \\mathbb{{Z}}_m): {span}")
            if ln.startswith("|") and ln.endswith("|") and "|" in span:
                errs.append(f"{path.name}:{idx}: unescaped '|' inside Markdown table math cell: {span}")
        # 2. No informal exclamation marks in prose
        prose_no_img = re.sub(r"!\[[^\]]*\]\([^)]*\)", "", clean)
        prose_no_ops = re.sub(r"\\!|!=|#!|\b[A-Za-z0-9]\!", "", prose_no_img)
        if "!" in prose_no_ops:
            errs.append(f"{path.name}:{idx}: informal '!' in academic prose: {prose_no_ops[:90]}")
        # 3. No hype words
        hm = HYPE_RX.search(clean)
        if hm:
            errs.append(f"{path.name}:{idx}: hype word '{hm.group(0)}' (Playbook §5.6)")
        # 4. Pure AMS / US English spelling
        bm = BRITISH_RX.search(clean)
        if bm:
            errs.append(f"{path.name}:{idx}: British spelling '{bm.group(0)}' (use AMS/US English)")
        # 5. No unformed entity or stale relative paths (allow historical errata URLs pointing to github.com/.../neon4-dossier)
        no_urls = re.sub(r"https?://\S+", "", ln)
        sm = STALE_RX.search(no_urls)
        if sm:
            errs.append(f"{path.name}:{idx}: forbidden/stale string '{sm.group(0)}'")
    return errs


def lint_tex_paper(path: pathlib.Path) -> list[str]:
    errs: list[str] = []
    lines = path.read_text(encoding="utf-8").splitlines()
    for idx, ln in enumerate(lines, 1):
        if ln.lstrip().startswith("%"):
            continue
        if re.search(r"\\ln\b", ln):
            errs.append(f"{path.name}:{idx}: stray \\ln (use \\log per §1 convention)")
        if re.search(r"\$[^$\n]*\d\.\.\d[^$\n]*\$", ln):
            errs.append(f"{path.name}:{idx}: raw '..' inside TeX math mode")
        hm = HYPE_RX.search(ln)
        if hm:
            errs.append(f"{path.name}:{idx}: hype word '{hm.group(0)}'")
        bm = BRITISH_RX.search(ln)
        if bm:
            errs.append(f"{path.name}:{idx}: British spelling '{bm.group(0)}'")
        if "0thernes LLC" in ln:
            errs.append(f"{path.name}:{idx}: forbidden '0thernes LLC'")
    return errs


def main() -> int:
    errs: list[str] = []
    errs.extend(lint_markdown_paper(ROOT / "paper" / "NEON4_ERDOS142_WHITE_PAPER.md"))
    errs.extend(lint_tex_paper(ROOT / "paper" / "NEON4_ERDOS142_WHITE_PAPER.tex"))
    if errs:
        print(f"MATH PROSE / LATEX LINT FAILED ({len(errs)} issues):")
        for e in errs[:40]:
            print("  -", e)
        return 1
    print("PASS: Math prose, AMS/US English, notation, LaTeX & table-pipe lint clean (0 issues).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
