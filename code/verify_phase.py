#!/usr/bin/env python3
"""Exact coefficient certificate for the full-block rank-five phase theorem.

Requires Python 3.9+ and SymPy (tested with 1.14). Run `python3 verify_phase.py`.
All computations take place in the rational polynomial ring Q[r,s], with
q = r^2, m = s*r^7 and b = m*q^12. No fitting or floating-point arithmetic.
"""
from functools import lru_cache
from itertools import combinations
from math import comb, factorial
from sympy import QQ
from sympy.polys.rings import ring

RING, r, s = ring("r,s", QQ)
FIELD_SIZE = r**2
MARKERS = s*r**7
BLOCKS = MARKERS*FIELD_SIZE**12
RANKS = (1, 2, 3, 4)


def binomial(n, k):
    if isinstance(n, int):
        return comb(n, k)
    numerator = RING.one
    for index in range(k):
        numerator *= n-index
    return numerator.quo_ground(factorial(k))


@lru_cache(None)
def gaussian(dimension, rank):
    if rank < 0 or rank > dimension:
        return RING.zero
    if rank == 0 or rank == dimension:
        return RING.one
    return (gaussian(dimension-1, rank-1)
            + FIELD_SIZE**rank * gaussian(dimension-1, rank))


@lru_cache(None)
def product_flags(dimension, labels, ranks):
    """Flags in a product of the subspace and Boolean lattices."""
    if not ranks:
        return RING.one
    top = ranks[-1]
    return sum(gaussian(dimension, i)*binomial(labels, top-i)
               * product_flags(i, top-i, ranks[:-1])
               for i in range(min(dimension, top)+1))


def subsets(items):
    return (part for size in range(len(items)+1)
            for part in combinations(items, size))


def gamma_pairs(blocks=BLOCKS):
    flag_h = {}
    for ranks in subsets(RANKS):
        flags = product_flags(8, MARKERS, ranks)
        if 4 in ranks:
            lower = ranks[:-1]
            # One new coalesced rank-four hyperplane replaces the selected
            # graph and the rank-(3,1) hyperplanes lying inside the same block.
            flags += blocks*(product_flags(4, 1, lower)
                             - product_flags(4, 0, lower)
                             - gaussian(4, 3)*product_flags(3, 1, lower))
        flag_h[ranks] = flags - sum(flag_h[part] for part in subsets(ranks)
                                    if part != ranks)

    def gamma(upper):
        coefficients = [RING.zero, RING.zero, RING.zero]
        for chosen in subsets(tuple(range(1, upper+1))):
            if all(b-a > 1 for a, b in zip(chosen, chosen[1:])):
                complement = tuple(rank for rank in RANKS if rank not in chosen)
                coefficients[len(chosen)] += flag_h[complement]
        return coefficients
    return gamma(3), gamma(4)


def coefficient_r(poly, degree):
    return sum(value*s**j for (i, j), value in poly.items() if i == degree)


def checked_band(poly, start=26, low=QQ(21,20), high=QQ(11,10)):
    """Prove positivity on r >= start, low <= s <= high.

    Substitute r = start+x and s = (low+high*y)/(1+y) with x,y >= 0.
    Multiplication by (1+y)^deg_s preserves the sign. Coefficientwise
    positivity proves the claim. The leading y^deg_s coefficient supplies
    the endpoint s = high, also at x=0.
    """
    width = int(poly.degree(1))
    degree = int(poly.degree(0))
    powers = [(low+high*s)**j * (1+s)**(width-j) for j in range(width+1)]
    rows = [RING.zero for _ in range(degree+1)]
    for (i, j), value in poly.items():
        rows[i] += value*powers[j]
    transformed = RING.zero
    for row in reversed(rows):
        transformed = transformed*(start+r)+row
    assert transformed[(0, 0)] > 0
    assert transformed[(0, width)] > 0
    assert all(value > 0 for value in transformed.values())
    return len(transformed)


def main():
    (a, b, c), (d, e, g) = gamma_pairs()
    assert a == d
    u, v = e-b, g-c
    dh, df = b*b-4*a*c, e*e-4*a*g
    crossing = a*v*v-b*u*v+c*u*u
    quantities = (
        ('A', a, 44, 1),
        ('B', b, 42, 3),
        ('C', c, 40, 1+s*s),
        ('U', u, 36, 1),
        ('V', v, 34, 2),
        ('delta_H', dh, 84, 5-4*s*s),
        ('delta_F', df, 84, 5-4*s*s),
        ('N', crossing, 112, s*s-1),
    )
    for name, poly, degree, expected in quantities:
        assert poly.degree(0) == degree
        assert coefficient_r(poly, degree) == expected
        terms = checked_band(poly)
        print(f"{name}: r-degree {degree}; leading {expected}; "
              f"positive transformed coefficients {terms}")

    assert coefficient_r(crossing, 111) == -2*s
    assert coefficient_r(dh, 83) == coefficient_r(df, 83) == 12*s
    gap = df-dh
    assert gap.degree(0) == 78 and coefficient_r(gap, 78) == -2
    print("Subleading terms: [r^111]N=-2s; [r^83]delta_H=[r^83]delta_F=12s.")
    print("Difference: delta_F - delta_H has r-degree 78 and leading coefficient -2.")
    print("Certified closed band: r >= 26 and 21/20 <= s <= 11/10.")


if __name__ == "__main__":
    main()
