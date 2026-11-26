#!/usr/bin/env python3
"""Verify the rank-five one-block transition and the equally weighted mean.

Run beside the existing verify.py, or point PYTHONPATH to its directory.
Python 3.9 or newer, standard library only. The generic proof is in
Truncation-and-the-midpoint.md.
"""
from fractions import Fraction
from verify import expand_gamma, gamma_pair, incidence_pair, sturm_count

Q = 17
MARKERS = 72616
BLOCKS = 42184423653117790794


def row(blocks):
    (a, b, c), (d, e, f) = gamma_pair(Q, MARKERS, blocks)
    assert a == d
    u, v = e-b, f-c
    assert min(a,b,c,u,v)>0
    j = a*v*v - b*u*v + c*u*u
    return a,b,c,u,v,j


def mul_one_plus_x(coeffs):
    return tuple(a+b for a,b in zip((0,)+coeffs, coeffs+(0,)))


def main():
    a,b,c,u,v,j = row(BLOCKS)
    a0,b0,c0,u0,v0,j0 = row(0)
    a1,b1,c1,u1,v1,j1 = row(1)
    assert (u0,v0) == (u1,v1) == (u,v)
    assert (a,b,c,j) == tuple(x + BLOCKS*(y-x) for x,y in
                               zip((a0,b0,c0,j0),(a1,b1,c1,j1)))
    boundary = Fraction(-j0,j1-j0)
    floor = boundary.numerator // boundary.denominator
    assert j1-j0 > 0 and 0 < boundary-floor < 1
    assert row(floor)[-1] < 0 < row(floor+1)[-1]
    assert floor == 42184423652309732796 and j > 0

    # Check both polynomial expressions, from different routes.
    h, f = incidence_pair(MARKERS, BLOCKS)
    assert (h, f) == (expand_gamma((a,b,c), 4), expand_gamma((a,b+u,c+v), 5))
    p = mul_one_plus_x(h)
    truncated = mul_one_plus_x((u,2*u+v,u))
    assert tuple(x-y for x,y in zip(f,p)) == (0,) + truncated + (0,)
    assert sturm_count(truncated)==3
    mean = tuple(Fraction(x+y,2) for x,y in zip(p,f))
    assert sturm_count(p) == sturm_count(f) == 5
    assert sturm_count(mean)==1 and sum((-1)**i*y for i,y in enumerate(mean))==0

    # The ordinary discriminant of d(s), as a polynomial in s, is 16*a*j.
    s2 = u*u
    s1 = 2*b*u - 4*a*v
    s0 = b*b-4*a*c
    assert s1*s1 - 4*s2*s0 == 16*a*j
    d = lambda s: s2*s*s+s1*s+s0
    assert d(0)>0 and d(1)>0
    assert d(Fraction(1,2)) == Fraction(-233676556116355887443029559429822521827866303,4)
    # Rigorous rational isolating intervals for both roots of d(s).
    assert d(0)>0>d(Fraction(1,10**9))
    assert d(Fraction(97,100))<0<d(Fraction(971,1000))
    print(f"Fixed-marker strict interlacing: b <= {floor} in the feasible range.")
    print(f"Fixed-marker weak and strict interlacing fail from b = {floor+1}.")
    print(f"Truncation gamma coefficients: U={u}, V={v}.")
    print(f"J at b={BLOCKS}: {j}.")
    print(f"Mean discriminant: {d(Fraction(1,2))}.")
    print("Real-root counts for (1+x) H, F, and their arithmetic mean: 5, 5, 1.")
    print("d(s) has a root in (0, 1/10^9) and in (0.970, 0.971).")


if __name__ == "__main__":
    main()
