#!/usr/bin/env python3
"""Exact two-parameter leading terms from bottom-up flag counts.

Run this next to audit_block_and_roots.py with Python 3.9+ and SymPy.
The five integer label samples used below suffice for polynomial interpolation:
a rank-4 flag chooses at most four distinct auxiliary labels. The selected
block correction is linear in the number of retained labels on a full fibre.
No leading coefficient is used to construct the interpolated polynomials.
"""
from math import factorial

import sympy as sp
from sympy.polys.rings import ring

from audit_block_and_roots import Q, RANKS, block_change, flag_count, gamma_tuples, subsets


R, r, s, t = ring("r,s,t", sp.QQ)
M = sp.Symbol("m")


def full_fibre_at(labels):
    flags = {ranks: flag_count(8, labels, ranks, Q)
             + labels*Q**12*block_change(ranks, Q) for ranks in subsets(RANKS)}
    h, f = gamma_tuples(flags)
    return [sp.Poly(g, Q) for g in h+f]


def full_fibre_polynomials():
    samples = [full_fibre_at(labels) for labels in range(5)]
    full = []
    for column in zip(*samples):
        differences = list(column)
        falling = sp.Integer(1)
        result = 0
        for j in range(len(samples)):
            result += differences[0].as_expr()*falling/factorial(j)
            differences = [b-a for a,b in zip(differences,differences[1:])]
            falling *= M-j
        full.append(sp.Poly(result, Q, M))
    return full


def weighted(poly):
    # q = r², m = s*r⁷.
    return sum((R(coef)*r**(2*i+7*j)*s**j for (i,j),coef in poly.terms()), R.zero)


def top(p):
    degree = p.degree(0)
    leading = sum((coef*s**j*t**k for (i,j,k),coef in p.items()
                   if i == degree), R.zero)
    return degree, leading


def main():
    if not __debug__:
        raise SystemExit("Run without -O so the certificate assertions are active.")
    full = full_fibre_polynomials()
    response = gamma_tuples({ranks: block_change(ranks, Q) for ranks in subsets(RANKS)})
    increments = response[0]+response[1]
    # Remove k=t*q^15 blocks from the full family.
    a,b,c,af,bf,cf = [weighted(poly) - t*r**30*weighted(sp.Poly(delta,Q,M))
                       for poly,delta in zip(full,increments)]
    assert a == af
    u, v = bf-b, cf-c
    dh, df = b*b-4*a*c, bf*bf-4*a*cf
    j = a*v*v-b*u*v+c*u*u
    du = df-dh
    expectations = [
        ("A",a,44,1), ("B",b,42,3+3*t), ("C",c,40,1+s**2+2*t),
        ("U",u,36,1), ("V",v,34,2),
        ("D_H",dh,84,5+10*t+9*t**2-4*s**2),
        ("D_F",df,84,5+10*t+9*t**2-4*s**2),
        ("J",j,112,s**2-1-4*t), ("D_F-D_H",du,78,6*t-2)]
    print("SymPy", sp.__version__)
    for name, p, degree, expected in expectations:
        observed = top(p)
        assert observed == (degree, expected), (name, observed)
        print(f"{name}: r-degree {degree}, leading coefficient {observed[1]}")
    c_j_squared = 1+4*t
    c_d_squared = (5+10*t+9*t*t).quo_ground(4)
    assert 4*(c_d_squared-c_j_squared) == (1-3*t)**2
    print("4*(c_D^2-c_J^2) = (1-3*t)^2 identically.")
    # Exact gamma-root and rational root-order checks at examples in each
    # component for a single feasible q, near the intended limiting ratios.
    from audit_block_and_roots import at, expanded
    q = 2**16
    for tau, num, den, expected in ((0,17,16,"HFFHFHFFH"), (1,7,3,"FHHFFFHHF")):
        labels = num * 256**7 // den
        k = tau*q**15
        h, f = at(q, labels, labels*q**12-k)
        hp, fp = expanded(h,4), expanded(f,5)
        p=hp*fp
        intervals=p.intervals(eps=sp.Rational(1,10**25))
        assert len(intervals) == 9 and p.gcd(p.diff()).degree()==0
        word=[]
        for (left,right),mult in intervals:
            assert mult==1 and right<0
            if left==right:
                owners=[letter for letter,poly in (("H",hp),("F",fp)) if poly.eval(left)==0]
            else:
                owners=[letter for letter,poly in (("H",hp),("F",fp))
                        if poly.eval(left)*poly.eval(right)<0]
            assert len(owners)==1
            word.extend(owners)
        assert "".join(word) == expected
        print(f"q={q}, k={k}, m={labels}: root order {expected}.")
    # Finite examples inside each opposite-signed upper transition. A binary
    # search proposes integer boundaries only. The endpoint signs and every
    # asserted mixed integer row are subsequently checked by direct counts.
    from functools import cache
    from audit_block_and_roots import discriminant
    mixed_labels = {}
    for tau,lower,upper,expected in ((0, 1, 2, (1,-1)), (1, 2, 3, (-1,1))):
        k = tau*q**15
        @cache
        def deltas(labels):
            return tuple(discriminant(g) for g in at(q,labels,labels*q**12-k))
        starts=[]
        for component in range(2):
            lo,hi=lower*256**7,upper*256**7
            assert deltas(lo)[component]>0>deltas(hi)[component]
            while hi-lo>1:
                middle=(lo+hi)//2
                if deltas(middle)[component]>0:
                    lo=middle
                else:
                    hi=middle
            assert deltas(lo)[component]>0>deltas(hi)[component]
            starts.append(hi)
        left,right=sorted(starts)
        assert left<right
        mixed_labels[tau] = left
        for labels in range(left,right):
            values = deltas(labels)
            assert all(sign*v>0 for sign,v in zip(expected,values))
        print(f"q={q}, t={tau}: at each m={left}..{right-1}, "
              f"discriminant signs are {expected}; {right-left} integer witnesses.")
    scale=256**7
    chain=[(1,3*scale,(0,1)), (1,mixed_labels[1],(0,5)),
           (1,7*scale//3,(4,5)), (1,2*scale,(4,5)),
           (0,3*scale//2,(0,1)), (0,mixed_labels[0],(4,1)),
           (0,17*scale//16,(4,5)), (0,scale//2,(4,5))]
    assert all(first[1]>second[1] for first,second in zip(chain,chain[1:]))
    assert chain[3][1]-chain[4][1]>=q**3
    for tau,labels,counts in chain:
        h,f=at(q,labels,labels*q**12-tau*q**15)
        assert min(h+f)>0
        dh,df=discriminant(h),discriminant(f)
        assert dh!=0 and df!=0 and ((4 if dh>0 else 0),(5 if df>0 else 1))==counts
    print(f"q={q}: eight decreasing nested stages feasible, roots counts verified.")
    print("All two-parameter checks passed.")


if __name__ == "__main__":
    main()
