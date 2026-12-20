"""Exact finite cross-checks for the change of variables and the skew constant."""
from itertools import product


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check(p, n, matrix):
    points = list(product(range(p), repeat=n))
    size = len(points)

    def add(x, y):
        return tuple((i+j) % p for i, j in zip(x, y))

    def sub(x, y):
        return tuple((i-j) % p for i, j in zip(x, y))

    def dot(x, y):
        return sum(i*j for i, j in zip(x, y)) % p

    def mat(x):
        return tuple(dot(row, x) for row in matrix)

    def trace(b):
        return p-1 if b % p == 0 else -1

    def norm(a):
        return p*sum(t*t for t in a) - sum(a)**2

    zero = (0,)*n
    kernel = [d for d in points if all(dot(mat(b), d) == dot(mat(d), b) for b in points)]
    for d in points:
        for offset in range(p):
            actual = sum(trace(offset + dot(mat(b), d) - dot(mat(d), b)) for b in points)
            target = size * trace(offset) if d in kernel else 0
            require(actual == target, "orthogonality")
    tests = 0
    for seed in range(3):
        f = {x: ((i*i+3*i+seed) % 7)-3 if seed else 1 for i, x in enumerate(points)}
        g = {x: ((2*i*i+seed*i) % 5)-2 if seed else 1 for i, x in enumerate(points)}
        h0 = points[(seed*3) % size]
        b0 = points[(seed*5) % size]
        g = {x: g[add(x, h0)] for x in points}
        direct = 0
        for h in points:
            coeff = [0]*p
            for x in points:
                coeff[dot(add(mat(h), b0), x)] += f[x]*g[add(x, h)]
            direct += norm(coeff)
        changed = 0
        energy = 0
        for s in points:
            for x in points:
                coeff = [0]*p
                for y in points:
                    h = sub(sub(s, x), y)
                    phase = dot(add(mat(h), b0), sub(x, y))
                    coeff[phase] += f[y]*g[sub(s, y)]
                energy += norm(coeff)
                changed += f[x]*g[sub(s, x)]*(p*coeff[0]-sum(coeff))
        mass = sum(v*v for v in f.values()) * sum(v*v for v in g.values())
        require(direct == changed, "change of variables")
        require(energy <= (p-1)*size*len(kernel)*mass, "Gram estimate")
        require(direct**2 <= (p-1)**2*size*len(kernel)*mass**2, "skew bound")
        if not seed and all(mat(x) == zero for x in points):
            require(direct**2 == (p-1)**2*size*len(kernel)*mass**2, "sharpness")
            require(direct**2 > (p-2)**2*size*len(kernel)*mass**2, "weaker factor accepted")
        tests += 1
    return tests


def main():
    total = 0
    for p in (5, 7):
        total += check(p, 0, ())
        total += check(p, 1, ((2,),))
        for matrix in (((0, 0), (0, 0)), ((1, 2), (2, 3)), ((0, 1), (0, 0))):
            total += check(p, 2, matrix)
    require(total == 30, "case count")
    print("30 exact examples passed. Both primes, dimensions 0 to 2, sharp and nonsymmetric cases.")


if __name__ == "__main__":
    main()
