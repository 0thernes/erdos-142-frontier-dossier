"""Build the study index from tracked lab studies and their own titles."""

import argparse
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
GUIDE = ROOT / "docs" / "STUDY_INDEX.md"
SECTIONS = {
    "Dilation, sampling and asymptotic tests": (
        "growth_bridge prime_block_doubling half_prime interval_models sp34_bridge interval_growth five_blocks uniform_doubling five_thirds scale_growth scale_limits growing_windows wide_windows real_windows scale_stability "
        "angle28 dyadic_regularity dyadic_sampling dyadic_splits rounded_cuts triangle_criterion half_triangle interior_moments block_duplication shift_pair layer_control constraint_deletion "
        "power_residual order_criterion cube_orbits orbit_transfer square_increment exceptional_cutoffs"
    ),
    "Adjacent lengths, distributions and prescribed prefixes": (
        "persistent_gap_km adjacent_agreement prime_windows adjacent_windows power_profiles adjacent_persistence profile_supplement persistent_gap "
        "uniform_variation period_transfer prefix_profiles quarter_windows adaptive_prefix gap_corridor partition_law uniform_prefix short_blocks prescribed_prefixes uniform_prefix_k3_wall"
    ),
    "Counting, maximal sets and games": (
        "local_curvature interval_shape adjacent_coefficients stride_centers rank_concentration saturation_powers "
        "scale_windows signed_slots wrapped_count nine_slots prime_thresholds mb5_boundary"
    ),
    "Optimization and moment relaxations": (
        "lasserre_fourier interval_l2_13 sa3-angle14 sa2_sparse_steps "
        "sa2_step_budget angle16 edge_transfer edge_moments edge_pairs triple_cutoff triple_endpoint triple_nearby triple_bands exact_cardinality sharp_copies sharp_copies_product fourier_direct boolean_extension bernoulli_layers"
    ),
    "Constructions, upper bounds and transfer to intervals": (
        "p9 behrend_depth5 behrend_depth_limit behrend_signed_radius affine_ceiling "
        "p11_staircase prefix_barrier five_uniform strict_cube torus7 fibre_growth two_fibres "
        "behrend_integer_transfer capset_lu_transfer four_ap_signed_circle"
    ),
    "Two-state constructions and independent checks": (
        "reflection_transfer issue6_review behrend_issue6_exact one_sided "
        "tower_envelope tower_envelope_record tower_rounded two_sided_tower two_state_audit strip6"
    ),
    "Finite restrictions, groups and bounded differences": (
        "finite_windows limsup attack18 ternary365 h5_five capacity32 angle23 dflow17"
    ),
}


def render() -> str:
    paths = subprocess.check_output(
        ["git", "ls-files", "-z", "--", "lab"], cwd=ROOT
    ).decode("utf-8").split("\0")
    studies = {p.split("/")[1] for p in paths
               if p.count("/") == 2 and p.endswith("/README.md")}
    sections = {heading: items.split() for heading, items in SECTIONS.items()}
    names = [name for group in sections.values() for name in group]
    if len(names) != len(set(names)):
        raise ValueError("A study appears under more than one heading.")
    missing = set(names) - studies
    if missing:
        raise ValueError(f"Missing study guides: {sorted(missing)}")
    if studies - set(names):
        sections["Further studies"] = sorted(studies - set(names))
    pdfs = [p for p in paths if p.count("/") == 2 and p.endswith(".pdf")
            and p.split("/")[1] in studies]
    lines = [
        "# Study index for Erdős #142", "",
        "Erdős #142 asks for an asymptotic formula for the largest size of a "
        "subset of an interval containing no arithmetic progression of a fixed "
        "length. The problem remains open.", "",
        f"Browse **{len(studies)} study guides** and **{len(pdfs)} PDFs**. "
        "The first link in each row opens the study guide. The last link "
        "opens its source directory. We count direct children of `lab/` with a "
        "tracked `README.md` and PDFs in those directories.", "",
        "## Where to start", "",
        "- [Research guide](RESEARCH_GUIDE.md) introduces the central questions "
        "and connects them to their proofs.",
        "- [Roadmap items 8–28](../lab/roadmap_review/ROADMAP-08-28.md) "
        "compares 21 targets at pinned revisions. Consult the studies below "
        "for later results.",
        "- [Counting and exchange bounds](../notes/ENTROPY_TRANSFER.md) "
        "explains why one fewer progression can mean fewer independent sets. "
        "The note links to the proof in the companion Atlas.",
        "- [Core reproduction](../REPLICATION.md) covers the separate 132-declaration "
        "Lean library, finite certificates and integrity checks. Each study "
        "defines its own proof and computational scope.",
        "- [Release history](../CHANGELOG.md) records changes between versions. "
        "The [v2.1.0 white paper](../paper/NEON4_ERDOS142_WHITE_PAPER.pdf) "
        "describes the earlier core.", "",
        "A formal proof covers the declarations in its source. Some papers "
        "also use unformalized theorems or conditional transfers. A successful "
        "finite computation applies within the tested range.", "",
    ]
    for heading, group in sections.items():
        lines.extend([f"## {heading}", "", "| Study and evidence | Papers | Files |",
                      "| --- | --- | --- |"])
        for name in group:
            base = f"lab/{name}/"
            first = (ROOT / base / "README.md").read_text(encoding="utf-8-sig").splitlines()[0]
            if not first.startswith("# "):
                raise ValueError(f"Expected a title in {base}README.md")
            title = first[2:].strip().replace("|", r"\|")
            docs = sorted(p for p in pdfs if p.startswith(base))
            papers = " · ".join(f"[{Path(p).stem if len(docs) > 1 else 'PDF'}](../{p})"
                                for p in docs) or "See guide"
            files = f"[Source](../{base})"
            if name in {"signed_slots", "rank_concentration", "tower_rounded"}:
                stem = {"signed_slots": "Signed", "rank_concentration": "Ranks", "tower_rounded": "Rounded"}[name]
                papers += f" · [TeX](../{base}{stem}.tex)"
                files += f" · [Lean](../{base}{stem}.lean) · [Replay](../{base}replay.py)"
            if name == "orbit_transfer":
                papers += f" · [TeX](../{base}Transfer.tex) · [Packing TeX](../{base}Packing.tex)"
                files += f" · [Criterion](../{base}OneChain.lean) · [Bound](../{base}SquareBound.lean) · [Replay](../{base}replay.py)"
            if name == "square_increment":
                papers += f" · [TeX](../{base}Square.tex) · Fourier extension under review"
                files += f" · [Lean](../{base}Sliding.lean) · [Replay](../{base}replay.py)"
            if name == "nine_slots":
                papers += f" · [TeX](../{base}Nine.tex)"
                files += f" · [Lean](../{base}Finish.lean) · [Replay](../{base}replay.py)"
            lines.append(f"| [{title}](../{base}README.md) | {papers} | {files} |")
        lines.append("")
    lines.extend(["---", "", "Run `python3 scripts/study_index.py --check` "
                  "from the repository root to compare this index with the tracked "
                  "studies. Use `--write` to refresh it.", ""])
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    args = parser.parse_args()
    content = render().encode("utf-8")
    if args.write:
        GUIDE.write_bytes(content)
    elif not GUIDE.exists() or GUIDE.read_bytes() != content:
        raise SystemExit("Stale study index. Run python3 scripts/study_index.py --write.")
    print("Study index matches tracked lab files.")


if __name__ == "__main__":
    main()
