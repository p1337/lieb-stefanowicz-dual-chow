#!/usr/bin/env python3
"""Rational certificate: two real-rooted dual Chow polynomials do not interlace.

Python 3.9+ (standard library). Run: python3 check_interlacing.py
The computation starts from the incidence recursions of Caiolo--Ferroni--Hoster
(Props. 4.6 and 4.7) applied to a selected Davis block family. It checks the
explicit coefficient lists, a five-point sign table and a one-cut Sturm proof.
It also checks an example retaining all blocks above any 60,000 labels.
No precomputed Lean output or other project file is required.
"""
from fractions import Fraction
from functools import lru_cache
from math import comb, prod

Q = 17
MARKERS = 72_616
BLOCKS = 42_184_423_653_117_790_794
# Polynomial coefficients below and throughout are in increasing powers of x.
H_EXACT = (
    1351219159341831706537664787, 6004262367812868172838055305,
    9372556621160596868108059305, 6004262367812868172838055305,
    1351219159341831706537664787,
)
F_EXACT = (
    1351219159341831706537664787, 7355497292090939780399860467,
    15376869780401630484389846241, 15376869780401630484389846241,
    7355497292090939780399860467, 1351219159341831706537664787,
)
LEFT = tuple(Fraction(a,b) for a,b in (
    (-2,1), (-303,190), (-1271,797), (-61531,38584), (-3,2),
))


@lru_cache(None)
def gaussian(d, i):
    num = prod(Q**(d-a)-1 for a in range(i))
    den = prod(Q**(i-a)-1 for a in range(i))
    value, remainder = divmod(num,den)
    assert remainder == 0
    return value


def add_lower(total, poly, gap, multiplicity, augmented):
    # Convolve with 1+x+...+x^(gap-1), or up to x^gap for the augmented case.
    weight = (-1)**(gap+1) * multiplicity
    for i,c in enumerate(poly):
        for shift in range(gap+int(augmented)):
            total[i+shift] += c*weight


@lru_cache(None)
def truncated(d, t, rank, augmented):
    """CFH on the rank truncation of the product of subspace and subset lattices."""
    if rank == 0:
        assert augmented
        return (1,)
    total = [0]*(rank+int(augmented))
    for i in range(min(d,rank-1)+1):
        for j in range(min(t,rank-1-i)+1):
            lower = truncated(i,j,i+j,True)
            add_lower(total, lower, rank-i-j, gaussian(d,i)*comb(t,j), augmented)
    return tuple(total)


def polynomials(m, b):
    # A selected block replaces one (4,0) and [4 choose 3]_q (3,1)
    # hyperplanes of the base truncation by a hyperplane of type (4,1).
    assert 0 <= m <= Q**4 and 0 <= b <= m*Q**12
    correction = tuple(new - old - gaussian(4,3)*marked for new,old,marked in zip(
        truncated(4,1,4,True), truncated(4,0,4,True), truncated(3,1,4,True)))
    results = []
    for aug in (False,True):
        total = list(truncated(8,m,5,aug))
        add_lower(total, correction, 1, b, aug)
        results.append(tuple(total))
    return tuple(results)


def value(poly, x):
    v = 0
    for c in reversed(poly):
        v = v*x+c
    return v


def sign(x):
    return int(x > 0)-int(x < 0)


def sturm(poly):
    seq = [tuple(map(Fraction,poly)),
           tuple(Fraction(d*c) for d,c in enumerate(poly) if d)]
    while True:
        remainder = list(seq[-2])
        divisor = seq[-1]
        while len(remainder)>=len(divisor):
            k = len(remainder)-len(divisor)
            lead = remainder[-1]/divisor[-1]
            for j,v in enumerate(divisor):
                remainder[k+j]-= lead*v
            while remainder and not remainder[-1]:
                remainder.pop()
        if not remainder:
            assert len(divisor)==1, "Repeated root"
            return seq
        seq.append(tuple(-a for a in remainder))


def variation(seq, cut):
    if cut is None:  # -infinity
        signs = [sign(p[-1])*(-1)**(len(p)-1) for p in seq]
    else:
        signs = [sign(value(p,cut)) for p in seq]
    nonzero = [s for s in signs if s]
    return sum(a!=b for a,b in zip(nonzero,nonzero[1:]))


def check_all_blocks():
    # Select every block in every retained fibre: choosing the labels alone
    # determines this minor. There are q^12 graph labels in each fibre.
    m = 60_000
    b = m*Q**12
    H,F = polynomials(m,b)
    left = (Fraction(-2), Fraction(-2591,1655), Fraction(-14,9),
            Fraction(-705,467), Fraction(-3,2))
    assert all(a<b for a,b in zip(left,left[1:])) and left[-1]<-1
    assert H==H[::-1] and F==F[::-1] and len(H)==5 and len(F)==6
    assert value(F,-1)==0 and value(H,-1)!=0
    signs = [(sign(value(H,x)),sign(value(F,x))) for x in left]
    assert signs == [(1,-1),(-1,-1),(-1,1),(-1,-1),(1,-1)]
    # The sign changes isolate H,F,F,H below -1. Their reciprocals, together
    # with F(-1)=0, exhaust both degrees and prove simple real-rootedness.
    # Since deg(F)=deg(H)+1, interlacing would require the first root to be F's.
    t = left[1]
    for p,expected in ((H,(4,3,0)), (F,(5,5,0))):
        seq = sturm(p)
        assert (variation(seq,None),variation(seq,t),variation(seq,0))==expected
    print(f"All-block example: m={m}, b={b}")
    print("Increasing root order: H F F H F(-1) H F F H")
    print(f"Below {t}: one H root and no F roots.")


def main():
    H,F = polynomials(MARKERS,BLOCKS)
    assert (H,F) == (H_EXACT,F_EXACT)
    assert H[::-1]==H and F[::-1]==F
    assert len(H)==5 and len(F)==6
    assert all(a<b for a,b in zip(LEFT,LEFT[1:])) and LEFT[-1]<-1
    signs = [(sign(value(H,x)),sign(value(F,x))) for x in LEFT]
    assert signs==[(1,-1),(1,1),(1,-1),(-1,-1),(1,-1)]
    for pt,(h,f) in zip(LEFT,signs):
        print(f"x={str(pt):>13}: sign(H)={h:+d}, sign(F)={f:+d}")

    # Four distinct open intervals: F, F, H, H, read from left to right.
    # Palindromicity supplies the reciprocal roots, ordered H, H, F, F.
    # F(-1)=0 supplies the ninth, which exhausts both degrees.
    assert value(F,-1)==0 and value(H,-1)!=0
    right = tuple(1/x for x in reversed(LEFT))
    assert all(a<b for a,b in zip(right,right[1:])) and right[0]>-1
    print("Open left intervals:", list(zip(map(str,LEFT[:-1]),map(str,LEFT[1:]))))
    print("Open right intervals:",list(zip(map(str,right[:-1]),map(str,right[1:]))))
    print("Increasing root order: F F H H F(-1) H H F F")

    # An independent, one-cut rational Sturm obstruction.
    t = Fraction(-1271,797)
    for name,p,expected in (("H",H,(4,4)),("F",F,(5,3))):
        seq = sturm(p)
        before,after = variation(seq,None),variation(seq,t)
        assert (before,after)==expected and value(p,t)!=0
        print(f"{name}: V(-infinity)={before}, V({t})={after}, "
              f"roots below {t}: {before-after}")
    check_all_blocks()


if __name__ == "__main__":
    main()
