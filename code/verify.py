#!/usr/bin/env python3
"""Exact rank-five dual Chow and dual right augmented Chow certificates.

Run with Python 3.9+; only modules in the standard library are required.
Coefficients are in ascending powers. The output includes both independent
polynomial computations, exact Sturm counts, and the original family check.
"""
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb
import json


RANKS = (1, 2, 3, 4)
Q = 17
B = 42_184_423_653_169_000_000
REMOVED = 576_564_056_000_000
B_PRIME = B - REMOVED
ROWS = (
    ("Davis", Q**4, Q**16, (0, 1)),
    ("M0", 72_617, B, (4, 5)),
    ("M1", 72_616, B, (0, 5)),
    ("M2", 72_615, B_PRIME, (4, 1)),
    ("M3", 72_614, B_PRIME, (0, 1)),
)


def subsets(ranks):
    return (selection for k in range(len(ranks) + 1)
            for selection in combinations(ranks, k))


@cache
def gaussian(q, n, k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(q, n-1, k-1) + q**k * gaussian(q, n-1, k)


@cache
def product_flags(q, d, markers, ranks):
    if not ranks:
        return 1
    r = ranks[-1]
    return sum(gaussian(q, d, i) * comb(markers, r-i)
               * product_flags(q, i, r-i, ranks[:-1])
               for i in range(max(0, r-markers), min(d, r)+1))


def gamma_pair(q, markers, blocks):
    flag_h = {}
    for ranks in subsets(RANKS):
        flags = product_flags(q, 8, markers, ranks)
        if 4 in ranks:
            lower = ranks[:-1]
            added = product_flags(q, 4, 1, lower)
            removed = (product_flags(q, 4, 0, lower)
                       + gaussian(q, 4, 3) * product_flags(q, 3, 1, lower))
            flags += blocks * (added - removed)
        flag_h[ranks] = flags - sum(flag_h[sub] for sub in subsets(ranks)
                                    if sub != ranks)

    def gamma(upper):
        values = [0, 0, 0]
        for selected in subsets(tuple(range(1, upper+1))):
            if all(b-a > 1 for a, b in zip(selected, selected[1:])):
                complement = tuple(r for r in RANKS if r not in selected)
                values[len(selected)] += flag_h[complement]
        return tuple(values)
    return gamma(3), gamma(4)


def expand_gamma(gamma, degree):
    return tuple(sum(g * comb(degree-2*j, k-j)
                     for j, g in enumerate(gamma) if j <= k <= degree-j)
                 for k in range(degree+1))


def discriminant(g):
    a, b, c = g
    return b*b - 4*a*c


# Independent incidence-algebra evaluation. No flag or gamma functions are
# used on this path. Subspace multiplicities use a product, not Pascal recursion.
@cache
def subspace_count(d, k):
    numerator = denominator = 1
    for j in range(k):
        numerator *= Q**(d-j)-1
        denominator *= Q**(k-j)-1
    quotient, remainder = divmod(numerator, denominator)
    assert remainder == 0
    return quotient


def interval_types(d, markers, rank):
    for i in range(max(0, rank-markers), min(rank, d)+1):
        j = rank-i
        yield (i, j, rank), subspace_count(d, i) * comb(markers, j)


def polynomials_from_lower(rank, proper):
    # Prop. 4.6 gives F; Prop. 4.7 gives H = F + sum (-x)^c F_lower.
    aug = [0]*(rank+1)
    monomials = [0]*(rank+1)
    for layer, multiplicity, lower in proper:
        gap = rank-layer
        assert gap > 0 and multiplicity >= 0
        sign = (-1)**gap
        for i, coefficient in enumerate(lower):
            term = multiplicity * sign * coefficient
            monomials[i+gap] += term
            for shift in range(gap+1):
                aug[i+shift] -= term
    chow = tuple(a+m for a, m in zip(aug, monomials))
    assert chow[-1] == 0
    return chow[:-1], tuple(aug)


@cache
def lower_augmented(d, markers, rank):
    if rank == 0:
        return (1,)
    proper = ((s, count, lower_augmented(*kind))
              for s in range(rank) for kind, count in interval_types(d, markers, s))
    return polynomials_from_lower(rank, proper)[1]


def incidence_pair(markers, blocks):
    proper = []
    for rank in range(5):
        counts = dict(interval_types(8, markers, rank))
        if rank == 4:
            counts[4, 0, 4] -= blocks
            counts[3, 1, 4] -= blocks * subspace_count(4, 3)
            counts[4, 1, 4] = blocks
        for kind, count in counts.items():
            proper.append((rank, count, lower_augmented(*kind)))
    return polynomials_from_lower(5, proper)


def trim(coefficients):
    while coefficients and coefficients[-1] == 0:
        coefficients.pop()
    return coefficients


def sturm_count(poly):
    # Exact Euclidean Sturm sequence; this also checks squarefreeness.
    p = [Fraction(a) for a in poly]
    deriv = [j*p[j] for j in range(1, len(p))]
    sequence = [p, deriv]
    while True:
        remainder = list(sequence[-2])
        divisor = sequence[-1]
        while len(remainder) >= len(divisor):
            shift = len(remainder)-len(divisor)
            factor = remainder[-1]/divisor[-1]
            for k, coefficient in enumerate(divisor):
                remainder[k+shift] -= factor*coefficient
            trim(remainder)
        if not remainder:
            break
        sequence.append([-a for a in remainder])
    assert len(sequence[-1]) == 1, "Repeated root"
    def variations(at_negative_infinity):
        signs = [s[-1] * ((-1)**(len(s)-1) if at_negative_infinity else 1) > 0
                 for s in sequence]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return variations(True)-variations(False)


def original_family_certificate():
    # Each product flag contains <=4 Gaussian factors of degree <=16
    # and at most one q-dependent ordinary binomial of degree <=16.
    # The block correction has degree <=16+3+3*16. Thus degree(D)<=160.
    # Interpolate -D(17+s) in the Newton basis binomial(s,j).
    maxdegree = 160
    samples = [tuple(-discriminant(g) for g in gamma_pair(q, q**4, q**16))
               for q in range(17, 17+maxdegree+1)]
    summary = []
    for sequence in zip(*samples):
        column = list(sequence)
        coefficients = []
        while column:
            coefficients.append(column[0])
            column = [b-a for a, b in zip(column, column[1:])]
        assert all(v > 0 for v in coefficients[:44])
        assert all(v == 0 for v in coefficients[44:])
        summary.append({"degree": 43, "positive_Newton_coefficients": 44,
                        "constant": coefficients[0]})
    return summary


def main():
    assert 72_617 <= Q**4 and 0 < REMOVED <= Q**12
    assert 0 <= B_PRIME <= 72_614 * Q**12
    records = []
    for label, markers, blocks, expected in ROWS:
        gamma = gamma_pair(Q, markers, blocks)
        expanded = tuple(expand_gamma(g, d) for g, d in zip(gamma, (4, 5)))
        incidence = incidence_pair(markers, blocks)
        assert incidence == expanded and all(min(g) > 0 for g in gamma)
        roots = tuple(sturm_count(p) for p in incidence)
        assert roots == expected
        records.append(dict(label=label, markers=markers, blocks=blocks,
                            gamma=gamma, discriminants=[discriminant(g) for g in gamma],
                            polynomials=incidence, simple_real_roots=roots))
    assert records[0]["discriminants"] == [
        -11062769241414341239970603495681493737981374532130995,
        -11061733404916469626152098526056073213151599377977031]
    print(json.dumps(dict(rows=records, davis_all_prime_powers=original_family_certificate()),
                     indent=2))


if __name__ == "__main__":
    main()
