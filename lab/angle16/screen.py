"""Compute guaranteed exclusions for L_r^+(n) <= n / r^(p/q) with integer arithmetic."""

import argparse


def colors(b, d):
    return (1 << d) * (1 + d * ((b - 1) ** 2 // 4))


def strongest(r, p=1, q=1, *, step=False):
    """Maximize the excluded length or step cutoff over positive integer b,d in this family.

    Return (end, b, d, total colors) or None if no pair passes. A tie uses larger b.
    """
    if min(r, p, q) < 1:
        raise ValueError("The level and both parts of the exponent must be positive.")
    factor = 2 if step else 1
    limit = r ** p
    best = None
    d = 1
    while (factor << d)**q < limit:
        lo, hi = 1, 2
        while (factor * colors(hi, d)) ** q < limit:
            lo, hi = hi, hi * 2
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if (factor * colors(mid, d)) ** q < limit:
                lo = mid
            else:
                hi = mid
        k = factor * colors(lo, d)
        if not k ** q < limit <= (factor * colors(lo + 1, d)) ** q:
            raise ArithmeticError("The strict color threshold was crossed incorrectly.")
        row = ((2*lo)**d, lo, d, k)
        best = row if best is None else max(best, row)
        d += 1
    return best


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("r", type=int, help="positive level")
    parser.add_argument("p", type=int, nargs="?", default=1, help="positive numerator")
    parser.add_argument("q", type=int, nargs="?", default=1, help="positive denominator")
    parser.add_argument("--step", action="store_true",
                        help="Test a cutoff on common differences, on intervals of any size.")
    args = parser.parse_args()
    if min(args.r, args.p, args.q) < 1:
        parser.error("Use positive integers for r, p and q.")
    best = strongest(args.r, args.p, args.q, step=args.step)
    print(f"Proposed upper bound at level {args.r} is n / {args.r}^({args.p}/{args.q}).")
    if best is None:
        print("No exclusion from this family.")
        return
    end, b, d, k = best
    print(f"b = {b}, d = {d}, colors = {k}. Verified {k}^{args.q} < {args.r}^{args.p}.")
    if args.step:
        print(f"Forbidding only steps up to {end} fails on every positive length.")
        print("Larger cutoffs remain undecided by this test.")
        return
    print(f"The proposed bound fails on every length 1 through {end}.")
    if end <= args.r:
        print("This does not exclude any lengths beyond the level.")
    print("Larger lengths remain undecided by this test.")


if __name__ == "__main__":
    main()
