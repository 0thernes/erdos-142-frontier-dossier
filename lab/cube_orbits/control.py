"""Test the quantifier distinction using integers only. No data from r_k."""
from fractions import Fraction


def staircase(n):
    if n < 2:
        raise ValueError("start at 2 or later")
    # Largest power of two no greater than log_2(n).
    return 1 << ((n.bit_length() - 1).bit_length() - 1)


def run():
    starts = range(2, 514)
    values = set()
    checks = 0
    for m in starts:
        b = Fraction(staircase(m**3), staircase(m))
        values.add(b)
        for j in (0, 1, 2, 4, 8):
            x = m ** (2**j)
            if staircase(x**4)*staircase(x) != staircase(x*x)**2:
                raise ValueError("nonzero square curvature")
            if Fraction(staircase(x**3), staircase(x)) != b:
                raise ValueError("ratio changed on a square orbit")
            checks += 1
    if values != {2, 4} or staircase(8) != 2 or staircase(27) != 4:
        raise ValueError("the independent orbit limits should disagree")
    print(f"{checks} exact checks. The cube ratios are 2 and 4 on different orbits.")


if __name__ == "__main__":
    run()
