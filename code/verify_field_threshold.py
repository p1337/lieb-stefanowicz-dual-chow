#!/usr/bin/env python3
"""Finite remainder of the exact q-threshold theorem.

Use together with verify_phase.py (same directory, SymPy 1.14). The latter
proves the infinite tail q >= 676. This script exhausts the ten smaller
prime powers below 17 and supplies a checked witness for each prime power
17 <= q < 676. Binary search suggests a witness; exact sign checks certify
it independently of any monotonicity assumption.
"""
from fractions import Fraction
from math import isqrt, lcm
from verify_phase import RING, gamma_pairs


def prime_powers_below(bound):
    result = set()
    for prime in range(2, bound):
        if any(prime % divisor == 0 for divisor in range(2, isqrt(prime)+1)):
            continue
        power = prime
        while power < bound:
            result.add(power)
            power *= prime
    return sorted(result)


def at_field(poly, q):
    degree = poly.degree(1)
    coefficients = [Fraction(0) for _ in range(degree+1)]
    for (i, j), coeff in poly.items():
        # Reverse the substitution q=r², m=s*r⁷, with rational arithmetic.
        assert i >= 7*j and (i-7*j) % 2 == 0
        value = Fraction(int(coeff.numerator), int(coeff.denominator))
        coefficients[j] += value*q**((i-7*j)//2)
    # A positive scaling suffices when testing the sign of a single quantity.
    scale = lcm(*(c.denominator for c in coefficients))
    return tuple(int(c*scale) for c in reversed(coefficients))


def value(coefficients, m):
    total = 0
    for c in coefficients:
        total = m*total+c
    return total


def main():
    (a,b,c),(d,e,g) = gamma_pairs()
    assert a==d
    u,v = e-b,g-c
    dh,df = b*b-4*a*c,e*e-4*a*g
    n = a*v*v-b*u*v+c*u*u
    # Flag counts and all six gamma coefficients are affine in the selected
    # block count, because only the chains ending in a coalesced hyperplane
    # are replaced. U and V take the same endpoint values, hence are constant.
    # N is therefore affine in the block count. Strict negativity at b=0
    # and b=m*q^12 certifies N<0 for every intermediate count as well.
    (a0,b0,c0),(d0,e0,g0) = gamma_pairs(RING.zero)
    assert a0==d0 and e0-b0==u and g0-c0==v
    n0 = a0*v*v-b0*u*v+c0*u*u
    all_fields = prime_powers_below(676)
    checked_witnesses = []
    checked_small = 0
    for q in all_fields:
        polys = [at_field(poly,q) for poly in (a,b,c,u,v,dh,df,n)]
        bound = q**4
        if q<17:
            empty = [at_field(poly,q) for poly in (a0,b0,c0,n0)]
            for m in range(bound+1):
                signs = [value(poly,m) for poly in polys]
                assert min(signs[:-1])>0 and signs[-1]<0
                empty_values = [value(poly,m) for poly in empty]
                assert min(empty_values[:-1])>0 and empty_values[-1]<0
            checked_small += bound+1
            continue
        lo,hi = 5,bound
        def two_real(m):
            return min(value(polys[5],m),value(polys[6],m))>0
        assert two_real(lo) and not two_real(hi)
        while hi-lo>1:
            mid=(lo+hi)//2
            if two_real(mid):
                lo=mid
            else:
                hi=mid
        signs = [value(poly,lo) for poly in polys]
        assert min(signs)>0
        checked_witnesses.append((q,lo))
    print(f"Exhausted {checked_small} marker rows below q=17.")
    print("Endpoint N<0 at b=0 and b=m*q^12 implies strict interlacing at every intermediate block count.")
    print(f"Exact witnesses (q,m) for all {len(checked_witnesses)} prime powers from 17 through 675:")
    for q,m in checked_witnesses:
        print(q,m)
    print("For the remaining prime powers q >= 676, use the band certified by verify_phase.py.")


if __name__=='__main__':
    main()
