"""Exact sparse elimination for the small experiments. No numerical tolerances."""

from math import gcd
from functools import reduce


def add_scaled(v, w, scale):
    out = v.copy()
    for i, b in w.items():
        a = out.get(i, 0) + scale*b
        if a:
            out[i] = a
        else:
            out.pop(i, None)
    return out


def obstruction(equations):
    """Return (d, lambda) with lambda A = 0 mod d, lambda b != 0 mod d,
    or None if the integer system is feasible. Column and row operations
    are unimodular. Row provenance is retained for a final exact recheck.
    This small implementation makes no polynomial runtime promise.
    """
    rows = [(v.copy(), b, {i: 1}) for i, (v, b) in enumerate(equations)]

    def certificate(d, mult):
        coeffs = {i: a % d for i, a in mult.items() if a % d}
        total, rhs = {}, 0
        for i, a in coeffs.items():
            row, b = equations[i]
            total = add_scaled(total, row, a)
            rhs += a*b
        assert d >= 2 and rhs % d and all(v % d == 0 for v in total.values())
        return d, coeffs

    while rows:
        keep = []
        for v, b, u in rows:
            g = reduce(gcd, v.values(), 0)
            if not g and b:
                return certificate(abs(b)+1, u)
            if g and b % g:
                return certificate(g, u)
            if g:
                keep.append((v, b, u))
        rows = keep
        if not rows:
            return None
        # Prefer short unit rows to keep the examples' proof coefficients small.
        i = min(range(len(rows)), key=lambda j: (
            min(abs(a) for a in rows[j][0].values()), len(rows[j][0]), j))
        v, b, u = rows[i]
        col = min(v, key=lambda c: (abs(v[c]), c))
        while True:
            v, b, u = rows[i]
            p = v[col]
            smaller = None
            for j, (w, h, t) in enumerate(rows):
                if j == i or col not in w:
                    continue
                q, r = divmod(w[col], p)
                rows[j] = (add_scaled(w, v, -q), h-q*b, add_scaled(t, u, -q))
                if r:
                    smaller = j
                    break
            if smaller is not None:
                i = smaller
                continue
            # The pivot column vanishes in all other rows. A column subtraction
            # changes only the pivot row and preserves the integral solution set.
            other = next((c for c, a in v.items() if a % p), None)
            if other is not None:
                v[other] %= p
                col = other
                continue
            if b % p:
                return certificate(abs(p), u)
            rows.pop(i)   # the eliminated variable is integrally reconstructible
            break
    return None
