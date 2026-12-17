# SPDX-License-Identifier: Apache-2.0
"""Exact host optimization for consecutive triples. Python 3.10+, standard library."""
from itertools import combinations


def require(ok, *details):
    if not ok:
        raise ValueError(details)


def bits(mask):
    """Increasing positions of set bits."""
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def encode(sites):
    return sum(1 << x for x in set(sites))


def ap3(n):
    return [encode((a, a + d, a + 2*d))
            for d in range(1, (n+1)//2) for a in range(n - 2*d)]


def maxima(n, edges, vertices, fixed=0, retain_all=False, cap=None):
    """Largest admissible subsets of vertices containing fixed.

    Constraints forbid arbitrary pairs or triples from edges. Maintain all
    pair conflicts active on the available sites. Selecting a site activates
    the residual pairs of its incident triples. Search each child in order,
    pruning only by the total number still available.
    """
    pairs = [0]*n
    links = [[] for _ in range(n)]
    for edge in edges:
        if edge & vertices != edge:
            continue
        require(2 <= edge.bit_count() <= 3)
        for i in bits(edge):
            rest = edge ^ (1 << i)
            if edge.bit_count() == 2:
                pairs[i] |= rest
            else:
                x, y = bits(rest)
                links[i].append((x, 1 << y, y, 1 << x))

    def select(i, remaining, active):
        remaining &= ~active[i]
        child = active.copy()
        for x, by, y, bx in links[i]:
            child[x] |= by
            child[y] |= bx
        return remaining, child

    remaining = vertices
    for i in bits(fixed):
        if not (remaining >> i & 1):
            return []
        remaining, pairs = select(i, remaining ^ (1 << i), pairs)

    best = -1
    winners = []

    def visit(chosen, size, remaining, active):
        nonlocal best
        if not retain_all and best == cap:
            return
        if size > best:
            best = size
            winners[:] = [chosen]
        elif size == best and retain_all:
            winners.append(chosen)
        while remaining and size + remaining.bit_count() >= best + int(not retain_all):
            v = remaining & -remaining
            remaining ^= v
            i = v.bit_length() - 1
            allowed = remaining & ~active[i]
            if size + 1 + allowed.bit_count() >= best + int(not retain_all):
                visit(chosen | v, size + 1, *select(i, remaining, active))

    visit(fixed, fixed.bit_count(), remaining, pairs)
    return winners


def solve(n):
    full = (1 << n) - 1
    triples = ap3(n)
    hosts = maxima(n, triples, full, retain_all=True)
    b = hosts[0].bit_count()
    extensions = {}
    for delta in [1, 2]:
        for i in range(n-delta):
            pair = 1 << i | 1 << (i+delta)
            opposite = 1 << (n-1-i) | 1 << (n-1-i-delta)
            if opposite in extensions:
                extensions[pair] = encode(n-1-k for k in bits(extensions[opposite]))
            else:
                examples = [v for v in hosts if v & pair == pair]
                extensions[pair] = examples[0] if examples else maxima(
                    n, triples, full, fixed=pair, cap=b-1)[0]
            witness = extensions[pair]
            require(witness & pair == pair and all(p & witness != p for p in triples))
    records = []
    for a in range(n - 2):
        edge = 7 << a
        pair_deaths = [p & ~edge for p in triples if (p & edge).bit_count() == 2]
        buffer = edge | encode(i for death in pair_deaths for i in bits(death))
        old_buffer = buffer | (1 << (a + 5))
        require(buffer == encode(range(max(0, a - 2), min(n, a + 5))))
        collisions = [p & ~edge for p in triples if (p & edge).bit_count() == 1]
        constraints = triples + collisions
        eligible = full & ~buffer
        iso = maxima(n, constraints, eligible)[0]
        require([e for e in triples if e & (edge | iso) == e] == [edge])
        d = d1 = sub = 0
        for host in hosts:
            raw = host & ~old_buffer
            candidate = host & eligible
            trimmed = candidate
            for conflict in collisions:
                if host & conflict == conflict:
                    raw &= ~(conflict & -conflict)
                if candidate & conflict == conflict:
                    trimmed &= ~(conflict & -conflict)
            if candidate.bit_count() > sub:
                sub = max(sub, maxima(n, collisions, candidate)[0].bit_count())
            require(raw & trimmed == raw)
            require([e for e in triples if e & (edge | trimmed) == e] == [edge])
            d, d1 = max(d, raw.bit_count()), max(d1, trimmed.bit_count())
        require(d <= d1 <= sub <= iso.bit_count() <= b - 2)
        switch = 0
        for i, j in combinations(bits(buffer & ~edge), 2):
            pair = 1 << i | 1 << j
            winner = maxima(n, constraints, eligible | pair, fixed=pair)
            if not winner:
                continue
            alt = winner[0]
            # The only extra triples involve distinct pairs of block sites.
            bad = [p for p in triples if p != edge and p & (edge | alt) == p]
            require(len(bad) == 2 and bad[0] & edge != bad[1] & edge and
                    {p & ~edge for p in bad} == {1 << i, 1 << j})
            if alt.bit_count() > switch.bit_count():
                switch = alt
        require(switch.bit_count()-1 <= b - 2)
        witnesses = [extensions[encode(pair)] for pair in combinations(bits(edge), 2)]
        t = min(w.bit_count() for w in witnesses) - 2
        require(max(iso.bit_count(), switch.bit_count()-1) <= t <= b-2)
        records.append((d, d1, sub, iso.bit_count(), switch.bit_count()-1, t, iso, switch, witnesses))
    values = [max(col) for col in list(zip(*records))[:6]]
    return b, len(hosts), values, records


if __name__ == "__main__":
    import sys
    for n in range(3, int(sys.argv[1])+1):
        b, count, values, records = solve(n)
        better = [a for a, row in enumerate(records) if row[4] > row[3]]
        print(n, b, count, *values, better, flush=True)
