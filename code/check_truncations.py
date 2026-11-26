#!/usr/bin/env python3
"""Exact positivity certificate for rank-four truncations of the Davis family.

Each tuple represents a polynomial in q with integer coefficients in increasing
order. Only the marker count m is interpolated. Its degree is at most five.
Python 3.9+, standard library only.
"""
from functools import cache
from math import comb


def add(*polys):
    return tuple(sum(p[j] for p in polys if j < len(p))
                 for j in range(max(map(len, polys), default=0)))


def scale(c, p):
    return tuple(c*v for v in p)


def mul(a, b):
    result = [0] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i+j] += x*y
    while len(result)>1 and result[-1]==0:
        result.pop()
    return tuple(result)


@cache
def gaussian(d, i):
    if i < 0 or i > d:
        return (0,)
    if i == 0 or i == d:
        return (1,)
    return add(gaussian(d-1, i-1), (0,)*i + gaussian(d-1, i))


@cache
def flags(d, m, ranks):
    if not ranks:
        return (1,)
    r = ranks[-1]
    terms = (scale(comb(m, r-i), mul(gaussian(d, i), flags(i, r-i, ranks[:-1])))
             for i in range(max(0, r-m), min(d, r)+1))
    return add(*terms)


def determinant(m):
    def f(*ranks):
        return flags(8, m, ranks)
    n, L, h = f(1), f(2), f(3)
    E = add(f(1,2), scale(-1,n), scale(-1,L), (1,))
    D = add(L, (-1,))
    A = add(f(1,2,3), scale(-1,f(1,2)), scale(-1,f(1,3)), scale(-1,f(2,3)),
            n, L, h, (-1,))
    B = add(f(1,3), f(2,3), scale(-1,n), scale(-1,L), scale(-2,h), (2,))
    return add(mul(B,E), scale(-1,mul(A,D)))


def main():
    # At the top recursion level binom(m,r-i) is polynomial in m of
    # degree <=r; all recursive calls have marker count r-i independent of m.
    # Thus deg_m(A),deg_m(B)<=3 and deg_m(D),deg_m(E)<=2.
    # The six finite differences determine the full polynomial with values in Z[q].
    row = [determinant(m) for m in range(6)]
    for j in range(6):
        c = list(row[0])
        while c and c[-1]==0:
            c.pop()
        assert c and min(c)>=0 and max(c)>0
        print(f"coefficient of binom(m,{j}), ascending q-powers: {c}")
        row = [add(v,scale(-1,u)) for u,v in zip(row, row[1:])]
    print("Each coefficient is positive at q>0; BE-AD>0 for every integer m>=0.")


if __name__ == "__main__":
    main()
