"""Find and certify the three cutoffs used in the figure by exact sign arithmetic."""
from fractions import Fraction as Q
from math import comb
from incidence_check import exact_polynomials
import csv
from pathlib import Path

def specialized(p, field):
    a=[Q(0) for _ in range(p.degree(1)+1)]
    for (i,j),v in p.items(): a[j]+=Q(int(v.numerator),int(v.denominator))*field**i
    return a

def value(a,x):
    s=0
    for v in reversed(a): s=s*x+v
    return s

def cutoff(a,cap):
    # Transform m=cap*t/(1+t) and clear the positive denominator. One
    # sign variation and opposite endpoint signs imply exactly one root.
    d=len(a)-1
    signs=[]
    for k in range(d+1):
        coeff=sum(a[j]*cap**j*comb(d-j,k-j) for j in range(k+1))
        if coeff: signs.append(coeff>0)
    assert sum(x!=y for x,y in zip(signs,signs[1:]))==1
    lo,hi=0,cap
    start=value(a,0)>0
    assert (value(a,cap)>0)!=start
    while hi-lo>1:
        mid=(hi+lo)//2
        v=value(a,mid)
        assert v
        if (v>0)==start: lo=mid
        else: hi=mid
    assert value(a,lo)*value(a,hi)<0
    return hi

def table():
    polys=exact_polynomials()
    for q in (17,25,32,49,64,81,121,169,256,361,529,729,1024,2048,4096,16384,65536,1048576):
        out=[cutoff(specialized(polys[k],q),q**4) for k in ['J','DF','DH']]
        yield (q,*out)

if __name__=='__main__':
    with (Path(__file__).parent/'boundaries.csv').open('w',newline='') as f:
        w=csv.writer(f);w.writerow(('q','first_J_positive','first_DF_negative','first_DH_negative'))
        for row in table():
            w.writerow(row)
            print(row,flush=True)
