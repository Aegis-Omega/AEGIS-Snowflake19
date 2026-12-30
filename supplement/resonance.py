"""Exact supplement to the Snowflake 19 paper. Python 3.10+, standard library.

Polynomials use integer coefficients in ascending order. Primitive normalization
changes no zero set. Every division in Bareiss or interpolation is checked.
Run: python3 -I supplement/resonance.py
"""
import json
from fractions import Fraction as F
from math import gcd, factorial
from pathlib import Path

if not __debug__:
    raise SystemExit("Assertions must be enabled.")

R = range(19)
U = range(64)


def det(a):
    """Fraction-free elimination with row interchanges."""
    a = [row[:] for row in a]
    n = len(a)
    sign, den = 1, 1
    for i in range(n - 1):
        k = next((k for k in range(i, n) if a[k][i]), None)
        if k is None:
            return 0
        if k != i:
            sign = -sign
            a[i], a[k] = a[k], a[i]
        for r in range(i + 1, n):
            for j in range(i + 1, n):
                v = a[i][i] * a[r][j] - a[r][i] * a[i][j]
                a[r][j], rem = divmod(v, den)
                assert not rem
        den = a[i][i]
    return sign * a[-1][-1]


def value(p, x):
    out = 0
    for a in reversed(p):
        out = out * x + a
    return out


def mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def primitive(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    if not p:
        return []
    d = gcd(*p) * (1 if p[-1] > 0 else -1)
    return [a // d for a in p]


def poly_gcd(p, q):
    p, q = primitive(p), primitive(q)
    while q:
        while len(p) >= len(q):
            t = [0] * (len(p) - len(q)) + q
            p = primitive([x*q[-1] - y*p[-1] for x, y in zip(p, t)])
        p, q = q, p
    return p


def interpolate(ys):
    """Integral Newton interpolation, checked at the full determining set."""
    p = [0] * len(ys)
    step, diff = [1], ys[:]
    for j in range(len(ys)):
        k, rem = divmod(diff[0], factorial(j))
        assert not rem
        for i, a in enumerate(step):
            p[i] += k * a
        step = mul(step, [-j, 1])
        diff = [b - a for a, b in zip(diff, diff[1:])]
    assert all(value(p, i) == y for i, y in enumerate(ys))
    return p


def label(x):
    return sum((5 <= x * 8**i % 19 <= 9) << i for i in range(6))


def main():
    spec = json.loads(Path(__file__).with_name('resonance.json').read_text())
    V, K, G = spec["visible"], spec["inverse"], spec["p"]
    assert spec['extra'] == [16] and spec['den'] == 8
    live = V + [16]
    assert len(set(live)) == 20 and set(live) <= set(U)
    W = [[(-1)**((u & label(x)).bit_count()) for x in R] for u in U]
    A = [W[u] for u in V]
    assert det(A) == 2**34
    assert all(sum(K[i][k]*A[k][j] for k in R) == 8*(i == j) for i in R for j in R)
    assert all(W[16][x] == A[0][x] + A[1][x] - A[5][x] for x in R)
    assert all(G[i][j] == G[j][i] for i in R for j in R)
    assert sum(G[i][i] for i in R) == 0 and G[5][15] == 18
    Z = 19 + sum(g*g for row in G for g in row)
    assert Z == 6971
    gap = [[(label(x) ^ label(y)).bit_count() for y in R] for x in R]
    assert max(map(max, gap)) == 4

    def diag(u, B):
        p = [0]*5
        for x in R:
            for y in R:
                p[gap[x][y]] += W[u][x]*W[u][y]*B[x][y]
        return p

    def off(u, v):
        return sum(W[u][x]*W[v][y]*G[x][y] for x in R for y in R)
    assert all(off(u, v) == 0 for u in live for v in live if u != v)
    out = [diag(u, G) for u in live]
    assert all(value(p, F(1, 3)) == 0 for p in out)
    dyadic = F(683, 2048)
    maxval = max(abs(value(p, dyadic))/64 for p in out)
    amp = F(18)/maxval
    assert amp == F(2533274790395904, 18466435603)
    assert amp > 137182
    # The two states are (I +/- G)(I +/- G)^T / Z. Their difference is 4G/Z.
    print("trace", Z, "contrast offset", dyadic-F(1, 3), "amplification", amp)

    # When the off-diagonal observations vanish, A X A^T = diag(t).
    # Thus 64 X = K diag(t) K^T. Row 16 forces t_0=t_1=t_5=0.
    H = [[diag(u, [[K[x][i]*K[y][i] for y in R] for x in R])
          for i in R] for u in V]
    t = [off(u, u) for u in V]
    assert t[0] == t[1] == t[5] == 0 and any(t)
    assert all(sum(h[i][d]*t[i] for i in R) == 64*out[r][d]
               for r, h in enumerate(H) for d in range(5))
    # A second, non-spectral decomposition of the same invisible direction.
    assert all(a % 32 == 0 for a in t)
    masses = [[max(sign*a//32, 0) for a in t] for sign in [1, -1]]
    assert [dict((r, b) for r, b in zip(V, a) if b) for a in masses] == [
        {23: 2, 37: 5, 60: 1, 49: 7, 12: 3},
        {30: 2, 44: 5, 53: 1, 56: 7, 5: 3}]
    Aplus, Aminus = [ [[sum(K[x][i]*K[y][i]*a[i] for i in R)
                        for y in R] for x in R] for a in masses ]
    for a, B in zip(masses, [Aplus, Aminus]):
        assert all(b >= 0 for b in a)
        assert sum(bool(b) for b in a) == 5
        assert sum(B[i][i] for i in R) == 254
        # Invertible congruence; the diagonal below certifies rank and inertia.
        C = [[sum(A[i][k]*B[k][j] for k in R) for j in R] for i in R]
        assert all(sum(C[i][k]*A[j][k] for k in R) == 64*a[i]*(i == j)
                   for i in R for j in R)
    assert all(Aplus[i][j] - Aminus[i][j] == 2*G[i][j] for i in R for j in R)
    assert all(value(diag(s,Aplus), F(1,3)) == value(diag(s,Aminus), F(1,3))
               for s in live)
    print("rank-five collision: traces 254, 254, difference G/127 after normalization")
    # The rows in I with no contribution to the one extra row are the pivots.
    extra = [sum(W[16][x]*K[x][i] for x in R) for i in R]
    assert extra == [8,8,0,0,0,-8] + [0]*13
    assert sum(x == 0 for x in extra) == 16
    assert all(value(p,F(1,3)) == 0 and p[0] == 0 for p in out)
    # An independent rank check at the exceptional rational parameter.
    H3 = [[sum(a*3**(4-k) for k, a in enumerate(p)) for p in row] for row in H]
    assert all(sum(row[i]*t[i] for i in R) == 0 for row in H3)
    assert any(det([row[:i]+row[i+1:] for j,row in enumerate(H3) if j != i])
               for i in R if t[i])
    print("rank at 1/3", 18, "kernel dimension of the full response", 1)

    # Test the exact 20-by-16 joint-profile criterion on all surviving rows.
    # A 15-by-15 minor is nonzero. The displayed t kills all 16 columns jointly.
    jcols = [i for i in R if extra[i] == 0]
    profile3 = [[sum(W[s][x]*W[s][y]*K[x][i]*K[y][i]*3**(4-gap[x][y])
                     for x in R for y in R) for i in jcols] for s in live]
    assert all(sum(b*t[i] for b, i in zip(row, jcols)) == 0 for row in profile3)
    assert all(all(b > 0 for b in row) for row in profile3)
    assert any(det([[profile3[r][j] for j in range(16) if j != skip]
                    for r in jcols if r != jcols[skip]])
               for skip in range(16) if t[jcols[skip]])
    print("joint matrix 20 x 16: each entry positive, rank 15, nullity 1")
    # Degrees at most 4*19 and 4*18. One surplus point checks interpolation.
    vals, minors = [], []
    for j in range(78):
        A0 = [[value(p, j) for p in row] for row in H]
        vals.append(det(A0))
        minors.append(det([r[1:] for r in A0[1:]]))
    p = interpolate(vals[:77])
    q = interpolate(minors[:73])
    assert value(p, 77) == vals[77]
    assert all(value(q, j) == minors[j] for j in range(73, 78))
    assert value(p, 1) == 64**19
    gcd_expected = [0]*28 + [1]
    for factor in ([[1, 1]]*7 + [[-1, 3], [-1, -1, -1, 1]]):
        gcd_expected = mul(gcd_expected, factor)
    assert poly_gcd(p, q) == gcd_expected
    print("primitive gcd = c^28 (c+1)^7 (3c-1) (c^3-c^2-c-1)")
    # c^3 <= c^2 throughout (0,1]. Hence 1/3 is the only possible root.
    left, right = F(37,66), F(171,305)
    assert F(1,3) < left < right < 1
    assert value(p, left)*value(p, right) < 0
    print("the 19-row determinant alone changes sign between", left, "and", right)
    print("PASS: the 20-row mask has exactly one exceptional contrast in (0,1].")


if __name__ == "__main__":
    main()
