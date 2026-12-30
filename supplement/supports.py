"""Exact, independent finite check for supports of size < 24.

Python 3.10+. No floating point and no third-party dependencies. See the
manuscript for reduction from arbitrary complex coefficients to signed graphs.
Use --catalogue PATH to write a reproducible list of the 1,196 minimal masks.
"""
from collections import Counter
from itertools import combinations, product
from math import comb
from argparse import ArgumentParser
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

V = range(7)
H = range(64)
E = [(i, j) for i, j in combinations(V, 2)
     if j == 6 or j-i != 3]
bits = [(1 << i) | (1 << j) for i, j in E]
chars = [[1-2*((s & e).bit_count() % 2) for s in H] for e in bits]
freq = {sum(int(5 <= (8**j*x) % 19 <= 9) << j for j in range(6))
        for x in range(19)}
assert len(freq) == 19 and {b & 63 for b in bits} == freq - {0}


def spanning(edges):
    """Fix an arbitrary spanning forest. Edge signs off the forest are free."""
    groups = [{v} for v in {i for j in edges for i in E[j]}]
    tree, extra = [], []
    for i in edges:
        left, right = (next(g for g in groups if u in g) for u in E[i])
        if left == right:
            extra.append(i)
        else:
            left.update(right)
            groups.remove(right)
            tree.append(i)
    if len(groups) == 1:
        yield tree, extra


def signings(values, rest):
    if not rest:
        yield values
        return
    for a in (1, -1):
        yield from signings([x+a*y for x, y in zip(values, chars[rest[0]])], rest[1:])


def translated_masks(v, target):
    base = [i for i, x in enumerate(v) if x != target]
    return {sum(1 << (i ^ t) for i in base) for t in H}


def graph_search():
    """Scan even subgraphs, fixing tree signs and then undoing all translations."""
    totals, collection = Counter(), set()
    graphs = count = 0
    for m in range(1, 1 << 18):
        parity = 0
        for j, edge in enumerate(bits):
            if m & (1 << j):
                parity ^= edge
        if parity:
            continue
        edges = [j for j in range(18) if m & (1 << j)]
        for tree, extra in spanning(edges):
            graphs += 1
            first = [sum(chars[i][s] for i in tree) for s in H]
            for v in signings(first, extra):
                count += 1
                for a, k in Counter(v).items():
                    if k <= 40:
                        continue
                    # Every tree switch represents 2^len(tree) signings.
                    # Global negation pairs the resulting words projectively.
                    totals[64-k, len(edges), abs(a)] += 1 << (len(tree)-1)
                    collection.update(translated_masks(v, a))
    print("even connected subgraphs", graphs, "tree-normalized signings", count)
    print("masks by (support size, active edges, absolute offset)", dict(sorted(totals.items())))
    assert totals == {(16,3,1):80, (16,4,0):204, (20,7,1):576, (20,8,0):336}
    assert len(collection) == sum(totals.values())
    return collection


def quartets():
    out = set()
    n = 0
    for a, b, c, d in combinations(sorted(freq), 4):
        if a ^ b ^ c ^ d:
            continue
        n += 1
        for r, t in product((0,1), repeat=2):
            mask = sum(1 << s for s in H
                       if (s & (a ^ b)).bit_count() % 2 == r
                       and (s & (a ^ c)).bit_count() % 2 == t)
            assert mask.bit_count() == 16 and mask not in out
            out.add(mask)
    assert n == 71 and len(out) == 284
    return out


def products():
    """Build supports directly from the two product formulas in the paper."""
    sign = [[1-2*((s >> j) & 1) for j in V] for s in H]
    out, sizes = set(), Counter()
    for i, j in combinations(V, 2):
        common = [k for k in V if tuple(sorted((i, k))) in E
                  and tuple(sorted((j, k))) in E]
        for n in (3, 4):
            if n == 3 and (i, j) not in E:
                continue
            for leaves in combinations(common, n):
                slots = ((j,) + leaves) if n == 3 else leaves
                for eta, a, b, c in product((1,-1), repeat=4):
                    mask = sum(1 << s for s, x in enumerate(sign)
                               if (x[i] + eta*x[j]) *
                               (x[slots[0]] + a*x[slots[1]] + b*x[slots[2]] + c*x[slots[3]]))
                    assert mask.bit_count() == 20 and mask not in out
                    out.add(mask)
                    sizes[n] += 1
    print("three and four common leaves", dict(sizes))
    assert sizes == {3:576, 4:336}
    return out


def main(catalogue):
    # Orthogonality in the original frequency coordinates, with the constant.
    def character(s, t):
        return 1 - 2 * ((s & t).bit_count() % 2)
    assert all(sum(character(s, u) * character(s, v) for s in H) == 64 * (u == v)
               for u in freq for v in freq)
    print("Walsh Gram entries", len(freq)**2, "orthogonal with squared norm 64")
    direct = quartets() | products()
    assert graph_search() == direct
    masks = sorted(direct, key=lambda m:(m.bit_count(), m))
    pairs = Counter((i | j).bit_count() for i, j in combinations(masks, 2))
    assert sum(pairs.values()) == comb(1196,2) and min(pairs) == 24
    print("unordered pairs tested",sum(pairs.values()),"minimum union",min(pairs))
    for n in range(16,24):
        count = sum(comb(64-m.bit_count(), n-m.bit_count()) for m in masks if m.bit_count() <= n)
        print(f"erasures {n:2d}   failing masks {count:>12,d}")
    # A check on the strict cutoff. At 24, inclusion by two masks is possible.
    unions = Counter(i | j for i, j in combinations(masks, 2) if (i | j).bit_count() == 24)
    assert pairs[24] == 11712 == sum(unions.values())
    hist = Counter()
    for u, multiplicity in unions.items():
        r = sum(m & u == m for m in masks)
        assert comb(r,2) == multiplicity
        hist[r] += 1
    print("pairs reaching 24",pairs[24], "distinct unions",len(unions))
    print("24-site overlaps by number of catalogue members", dict(sorted(hist.items())))
    assert sum(hist.values()) == len(unions)
    # The sharp 22-site pooling example has full scalar rank. The two
    # distinct missing sites complete minimal obstructions of size 16.
    pool = sum(1 << i for i in H if i % 2 == 0 and (i & 6) != 6 and i not in (2,4))
    assert pool.bit_count() == 22
    assert not any(m & pool == m for m in masks)
    assert all(sum((m & (pool | (1 << i))) == m for m in masks) == 1 for i in (2,4))
    assert (pool | 20) in unions
    if catalogue:
        catalogue.write_text("size\tmask_hex_lsb_sensor_0\terased_sensors\n"+"".join(
            f"{m.bit_count()}\t{m:016x}\t"+",".join(str(i) for i in H if m & (1 << i))+"\n"
            for m in masks), encoding="ascii")
    print("PASS   signed graph enumeration agrees exactly with the closed product formulas")


if __name__ == "__main__":
    p = ArgumentParser()
    p.add_argument("--catalogue", type=Path)
    main(p.parse_args().catalogue)
