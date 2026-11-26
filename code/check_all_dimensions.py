#!/usr/bin/env python3
"""Uniform proof for arbitrary projective dimension, in Z[q,z].
Run beside check_truncations.py. Python 3.9+, standard library only.
"""
from itertools import product
from math import comb
from check_truncations import flags


def lift(poly):
    """Include Z[q] in Z[q,z], storing only nonzero monomial coefficients."""
    return {(i,0): a for i,a in enumerate(poly) if a}


def add(*terms):
    """Add signed multiples of bivariate polynomials."""
    out = {}
    for weight, poly in terms:
        for e, v in poly.items():
            out[e] = out.get(e, 0) + weight*v
    return {e:v for e,v in out.items() if v}


def mul(a, b):
    out = {}
    for (i,j), u in a.items():
        for (k,l), v in b.items():
            e = (i+k,j+l)
            out[e] = out.get(e,0) + u*v
    return {e:v for e,v in out.items() if v}


ONE = lift((1,))
G = mul(lift((1,1)),lift((1,1,1)))


def scaled_gaussian(i):
    """Return G*[d choose i]_q in q,z=[d-4]_q, for d>=4 and i<=3."""
    residual = [G,G,lift((1,1,1)),ONE][i]
    for j in range(i):
        a = 4-j
        factor = add((1,lift((1,)*a)), (1,{(a,1):1}))
        residual = mul(residual,factor)
    return residual


def four_rank_determinant(f, unit):
    n,L,h = f(1),f(2),f(3)
    E = add((1,f(1,2)),(-1,n),(-1,L),(1,unit))
    D = add((1,L),(-1,unit))
    A = add((1,f(1,2,3)),(-1,f(1,2)),(-1,f(1,3)),(-1,f(2,3)),
            (1,n),(1,L),(1,h),(-1,unit))
    B = add((1,f(1,3)),(1,f(2,3)),(-1,n),(-1,L),(-2,h),(2,unit))
    return add((1,mul(B,E)),(-1,mul(A,D)))


def scaled_determinant(m):
    def f(*ranks):
        r = ranks[-1]
        return add(*((comb(m,r-i), mul(scaled_gaussian(i),lift(flags(i,r-i,ranks[:-1]))))
                   for i in range(max(0,r-m),r+1)))
    return four_rank_determinant(f,G)


def small_dimension_determinant(d,m):
    return four_rank_determinant(lambda *s:lift(flags(d,m,s)),ONE)


def value(poly, q, z):
    return sum(c*q**a*z**b for (a,b),c in poly.items())


def check_row(row, name):
    print(name)
    for j in range(6):
        c = row[0]
        assert c and min(c.values())>0
        assert any(b==0 for a,b in c), "positivity needed also at z=0"
        print(f"  {j}: {len(c)} nonzero monomials, min coefficient {min(c.values())},"
              f" degrees ({max(a for a,b in c)}, {max(b for a,b in c)})")
        row = [add((1,b),(-1,a)) for a,b in zip(row,row[1:])]


def main():
    check_row([scaled_determinant(m) for m in range(6)],
              "d>=4: G^2*(BE-AD), binomial basis in m")
    for d in (1,2,3):
        check_row([small_dimension_determinant(d,4-d+j) for j in range(6)],
                  f"d={d}: BE-AD, binomial basis in m-(4-d)")
    # Extra agreement check with direct Gaussian recursion in concrete dimensions.
    for q,d,m in product((2,3,17),(4,5,8,11),(0,2,5)):
        z=sum(q**j for j in range(d-4))
        assert value(scaled_determinant(m),q,z) == (
            value(G,q,z)**2 * value(small_dimension_determinant(d,m),q,0))
    print("Uniform certificate passed for every d>=1 and m>=0 with d+m>=4.")


if __name__ == "__main__":
    main()
