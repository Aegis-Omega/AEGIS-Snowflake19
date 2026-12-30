"""Independent finite certificate for the count through 25 erasures.

Python 3.10 or later. Every test uses integers. No Lean dependency.
"""
from collections import Counter, defaultdict
from itertools import permutations, product, combinations
from math import comb, gcd
from argparse import ArgumentParser
from pathlib import Path

if not __debug__:
    raise SystemExit("Assertions must be enabled.")

H = range(64)
ALL = (1 << 64) - 1
F = sorted(sum((5 <= (pow(8, j, 19) * x % 19) <= 9) << j for j in range(6))
           for x in range(19))
assert len(set(F)) == len(F) == 19
W = [[1 - 2 * ((s & e).bit_count() % 2) for e in F] for s in H]


def pack(it):
    return sum(1 << x for x in it)


def sites(S):
    return [s for s in H if (S >> s) & 1]


def translate(S, t):
    # A translation exchanges alternating blocks of length 2^i for each bit i of t.
    for i in range(6):
        bit = 1 << i
        if bit & t:
            low = HALVES[i]
            S = ((S & low) << bit) | ((S >> bit) & low)
    return S


HALVES = [pack(s for s in H if not (s >> j) & 1) for j in range(6)]


def ternary():
    """Enumerate projective words, normalizing signs by translation.

    A nonzero coefficient over F3 has two signs. Translation and global negation
    add affine functions to the sign bits. At each independent (1,e) we can set
    the sign to +, at each dependent (1,e) both signs must be traversed.
    P,N store the sites at +1 and -1, respectively, after each addition.
    """
    cols = [pack(s for s in H if W[s][j] == 1) for j in range(len(F))]
    ext = [64 | e for e in F]
    by_size = defaultdict(set)
    counts = Counter()
    visits = 0

    def visit(i, P, N, span):
        nonlocal visits
        if i == len(F):
            visits += 1
            if P | N:
                n = (P | N).bit_count()
                counts[n] += len(span) // 2
                if n <= 25:
                    by_size[n].update(translate(P | N, t) for t in H)
            return
        visit(i+1, P, N, span)
        a, v = cols[i], ext[i]
        Z = ALL ^ (P | N)
        # For a character taking value + at bits of a, Z goes to +, P to -, N to 0.
        new_p, new_n = (Z & a) | (N & ~a), (P & a) | (Z & ~a)
        if v in span:
            visit(i+1, new_p, new_n, span)
            visit(i+1, (N & a) | (Z & ~a), (Z & a) | (P & ~a), span)
        else:
            visit(i+1, new_p, new_n, span.union(u ^ v for u in span))
    visit(0, 0, 0, frozenset([0]))
    assert sum(counts.values()) == (3**19-1)//2
    print("projective ternary words", sum(counts.values()), "normalized visits", visits)
    print("weight, words, distinct supports", [(n, counts[n], len(by_size[n])) for n in sorted(by_size)])
    return by_size


def maps():
    """All six-bit permutations preserving the three missing edges."""
    for p in permutations(range(3)):
        for flip in product(range(2), repeat=3):
            im = [p[j % 3] + 3 * (flip[j % 3] ^ (j // 3)) for j in range(6)]
            arr = [pack(im[i] for i in range(6) if (s >> i) & 1) for s in H]
            assert sorted(arr[v] for v in F) == F
            yield arr


PERMS = list(maps())


def orbit(S):
    out = set()
    for perm in PERMS:
        T = pack(perm[s] for s in sites(S))
        out.update(translate(T, t) for t in H)
    return out


def reps(masks):
    pool = set(masks)
    while pool:
        S = min(pool)
        part = orbit(S)
        assert part <= pool
        pool -= part
        yield S, part


def rref(mat, width):
    """Exact integer row reduction, with nonunit pivots."""
    M = [row[:] for row in mat]
    piv = []
    for j in range(width):
        i = len(piv)
        k = next((k for k in range(i, len(M)) if M[k][j]), None)
        if k is None:
            continue
        M[i], M[k] = M[k], M[i]
        a = M[i][j]
        for k, row in enumerate(M):
            if k != i and row[j]:
                v = [a*x-row[j]*y for x,y in zip(row, M[i])]
                d = gcd(*v)
                M[k] = [x//d for x in v] if d else v
        piv.append(j)
    return M, piv


def checks(S):
    """Return rank and a full basis of the left kernel for the remaining rows."""
    V = sites(ALL ^ S)
    mat = [W[s]+[int(s == t) for t in V] for s in V]
    reduced, piv = rref(mat, 19)
    Y = reduced[len(piv):]
    assert all(not any(y[:19]) for y in Y)
    cols = {s:[y[19+i] for y in Y] for i,s in enumerate(V)}
    return len(piv), cols


def extend(S, cols, limit):
    """Test extra erased entries against the left kernel."""
    V = tuple(cols)
    for k in range(1, limit+1):
        for D in combinations(V, k):
            C = [cols[s] for s in D]
            if len(rref(C, len(C[0]))[1]) < k:
                yield S | pack(D)


def certify_minimal(S):
    # A single lost dimension and every possible restoration fixes the defect.
    assert checks(S)[0] == 18
    assert all(checks(S ^ (1 << i))[0] == 19 for i in sites(S))


def lift(T, old):
    """Complete the 22- and 24-site modular obstructions over the rationals."""
    assert set(T) == {16,20,22,24}
    assert (T[16] | T[20]) == old
    assert [len(T[k]) for k in (16,20,22,24)] == [284,912,288,9936]
    # Check even the old supports, losing the need to trust a precomputed file.
    for S,_ in reps(old):
        certify_minimal(S)
    found, promoted = set(), set()
    ranks = Counter()
    for S,part in reps(T[24]):
        r,cols = checks(S)
        ranks[r] += len(part)
        if r == 19:
            assert not list(extend(S, cols, 1))
        elif r == 18:
            certify_minimal(S)
            found.update(part)
        else:
            assert r == 17 and sum((s & S) == s for s in old) == 3
    print("24-site ternary supports by rational survivor rank",dict(sorted(ranks.items())))
    assert ranks == {17:1168,18:8000,19:768}
    for S,part in reps(T[22]):
        rank,cols = checks(S)
        assert rank == 19
        bad = set(extend(S, cols, 3))
        pairs = {B for B in bad if B.bit_count() == 24}
        # Also verify the complete list of failed extensions by three positions.
        triples = {B | (1 << i) for B in pairs for i in sites(ALL ^ B)}
        assert len(pairs) == 5 and len(triples) == 200
        assert bad == pairs | triples
        print(f"22-site orbit 0x{S:016x} x {len(part)}  failed pairs {len(pairs)}  triples {len(triples)}")
        for B in pairs:
            promoted.update(orbit(B))
    assert len(promoted) == 1440 and promoted.isdisjoint(T[24])
    for S,_ in reps(promoted):
        certify_minimal(S)
    print("minimal 24-site supports", len(found), "+", len(promoted))
    return found | promoted


def census(old, new):
    """Compute overlaps in the complete catalogue. No assumptions about rank 17."""
    all_masks = sorted(old | new)
    assert len(all_masks) == 10636
    # Use one representative per symmetry orbit to test every possible pair type.
    for S,_ in reps(set(all_masks)):
        for R in all_masks:
            if S == R:
                continue
            n = (S | R).bit_count()
            if n <= 25:
                assert n == 24 and S in old and R in old
    overlaps = Counter(i | j for i, j in combinations(old, 2) if (i | j).bit_count() == 24)
    mult = Counter()
    for S, pairs in overlaps.items():
        k = sum(B & S == B for B in old)
        assert comb(k,2) == pairs
        mult[k] += 1
    assert mult == {3:1168,4:1368}
    # Distinct overlapping 24-sets have disjoint upper shadows at size 25.
    shadow = {S | (1 << i) for S in overlaps for i in sites(ALL ^ S)}
    assert len(shadow) == 40 * len(overlaps)
    excess = sum((r-1)*m for r,m in mult.items())
    assert excess == 6440
    print("overlap multiplicities", dict(sorted(mult.items())), "excess", excess, "shadow", len(shadow))
    for k, expected in [(24,107290922208), (25,477288845056)]:
        total = 284*comb(48,k-16) + 912*comb(44,k-20) + (len(new)-excess)*comb(40,k-24)
        print("erasures", k, "failing masks", total)
        assert total == expected


def main(dest, direct):
    T = ternary()
    if direct:
        reference = sorted((int(k),int(mask,16)) for k,mask in
                           (line.split() for line in direct.read_text().splitlines()))
        assert reference == sorted((k,m) for k in T for m in T[k])
        print("direct projective cross-check",len(reference),"distinct supports agree")
    data = Path(__file__).with_name("masks.tsv").read_text(encoding="ascii").splitlines()[1:]
    old = {int(line.split()[1],16) for line in data}
    new = lift(T,old)
    census(old,new)
    if dest:
        dest.write_text("".join(f"{S:016x}\n" for S in sorted(new)),encoding="ascii")
    print("PASS   exact catalogue through 25 deletions")


if __name__ == "__main__":
    p = ArgumentParser()
    p.add_argument("--catalogue",type=Path,help="write the additional 9440 minimal masks in hex")
    p.add_argument("--direct",type=Path,help="optional output of direct.cpp")
    args = p.parse_args()
    main(args.catalogue,args.direct)
