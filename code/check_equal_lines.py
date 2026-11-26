#!/usr/bin/env python3
"""Verify the rank-four equal-line determinant on a non-paving, non-PMD example.

The matroid is represented by projecting the 31 binary projective points in
dimension five from a generic point of the coordinate four-space. Arithmetic
below enumerates its exact flats through their binary preimages, as described
in the accompanying proof. Python 3.9+, standard library only.
"""
from collections import Counter
from itertools import combinations


def nonzero_span(basis):
    vectors = {0}
    for x in basis:
        vectors |= {v ^ x for v in vectors}
    return frozenset(vectors - {0})


def main():
    points = set(range(1, 32))
    special = frozenset(range(1, 16))
    lines = {nonzero_span(pair) for pair in combinations(points, 2)}
    planes = {nonzero_span(triple) for triple in combinations(points, 3)}
    planes = {p for p in planes if len(p) == 7 and not p <= special} | {special}
    n, k = len(points), 3
    assert {len(line) for line in lines} == {k}
    assert Counter(map(len, planes)) == {7: 140, 15: 1}
    L, h = len(lines), len(planes)
    incidences = [(line, p) for p in planes for line in lines if line <= p]
    n12 = sum(map(len, lines))
    T = sum(map(len, planes))
    n23 = len(incidences)
    n123 = sum(len(line) for line, p in incidences)
    A = n123 - n12 - T - n23 + n + L + h - 1
    B = T + n23 - n - L - 2*h + 2
    E = n12 - n - L + 1
    D = L - 1
    J = B*E - A*D
    U = sum(len(p) * (len(p)-1) for p in planes)
    assert T >= 3*n and T >= 3*h and U <= n*(T-h)
    assert k*(k-1)*J == (n-k)*((n*(T-h)-U)
                                  + (k-1)*(n*(T-2*h-n) + h + 2*n-1))
    assert min(A,B,E,D,J) > 0
    print(f"n={n}, k={k}, lines={L}, plane sizes={dict(sorted(Counter(map(len, planes)).items()))}")
    print(f"A={A}, B={B}, E={E}, D={D}, BE-AD={J}")
    print("The dual cubic strictly interlaces the augmented quartic.")


if __name__ == "__main__":
    main()
