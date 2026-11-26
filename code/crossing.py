"""Exact integer checks for the difference of the two gamma discriminants.

Use Python 3.9 or later. Running this file needs only the standard library.
Run crossing_symbolic.py beside it to check the symbolic positivity certificate.
"""
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb

RANKS = (1, 2, 3, 4)


def subsets(values):
    return (part for size in range(len(values) + 1)
            for part in combinations(values, size))


@cache
def gaussian(q, dim, rank):
    if rank == 0 or rank == dim:
        return 1
    return gaussian(q, dim - 1, rank - 1) + q**rank * gaussian(q, dim - 1, rank)


@cache
def flags(q, dim, labels, ranks):
    if not ranks:
        return 1
    last = ranks[-1]
    return sum(gaussian(q, dim, i) * comb(labels, last-i) *
               flags(q, i, last-i, ranks[:-1])
               for i in range(max(0, last-labels), min(dim, last)+1))


def gamma(q, labels, blocks):
    """Both gamma triples; q may also be a symbolic polynomial generator."""
    beta = {}
    for ranks in subsets(RANKS):
        count = flags(q, 8, labels, ranks)
        if 4 in ranks:
            lower = ranks[:-1]
            count += blocks * (flags(q, 4, 1, lower) - flags(q, 4, 0, lower)
                               - gaussian(q, 4, 3)*flags(q, 3, 1, lower))
        beta[ranks] = count - sum(beta[part] for part in subsets(ranks) if part != ranks)
    def triple(maximum):
        g = [0, 0, 0]
        for part in subsets(RANKS[:maximum]):
            if all(b > a+1 for a, b in zip(part, part[1:])):
                g[len(part)] += beta[tuple(r for r in RANKS if r not in part)]
        return tuple(g)
    return triple(3), triple(4)


def discriminant(g):
    a, b, c = g
    return b*b - 4*a*c


def omitted_increment(q):
    return q**6, q**2*(3*q**4+5*q**3+7*q**2+5*q+2), 2*q*(q+1)**2*(q*q+1)


def first_strictly_positive(full, response, maximum):
    """Isolate the unique positive zero between consecutive integer counts."""
    def test(k):
        return discriminant([a+k*u for a,u in zip(full, response)])
    # The quadratic is negative at zero and has positive leading coefficient.
    # Its two roots have opposite signs. A single positive root lies in range.
    assert discriminant(response) > 0 and test(0) < 0 < test(maximum)
    lo,hi = 0,maximum
    while hi-lo>1:
        middle = (lo+hi)//2
        if test(middle)>0:
            hi = middle
        else:
            lo = middle
    assert test(lo)<0<test(hi)
    return hi


def local_data(q, m):
    cap = m*q**12
    h, f = gamma(q, m, cap)
    a,b,_ = h
    u,v = f[1]-h[1],f[2]-h[2]
    delta_a,delta_b,_ = omitted_increment(q)
    intercept = u*(2*b+u)-4*a*v
    slope = 2*delta_b*u-4*delta_a*v
    assert intercept==discriminant(f)-discriminant(h)
    return cap,h,f,intercept,slope


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    q=17
    print("q=17; K_H,K_F are the first strictly positive-discriminant integer omissions")
    rows = [
        (61777,15144010270522,36710363004255),
        (72615,123266666544971298,123266668106939092),
        (72616,123272725558533982,123272725455883896),
        (83521,132426388841429066,132410680746701853),
    ]
    for m,expected_h,expected_f in rows:
        cap,h,f,g0,slope = local_data(q,m)
        assert slope>0
        k_cross=Fraction(-g0,slope)
        response=omitted_increment(q)
        kh=first_strictly_positive(h,response,cap)
        kf=first_strictly_positive(f,response,cap)
        assert (kh,kf)==(expected_h,expected_f)
        assert discriminant(gamma(q,m,cap-kh)[0])>0
        assert discriminant(gamma(q,m,cap-kf)[1])>0
        first='H' if kh>kf else 'F'
        print(f"m={m}, crossing={k_cross}, feasible={0<=k_cross<=cap}, "
              f"K_H={kh}, K_F={kf}, first loss as omissions decrease: {first}")
    # An in-range difference crossing need not entail any change of root count.
    cap,h,f,g0,slope=local_data(2,1)
    assert 0<Fraction(-g0,slope)<cap
    for k in range(cap+1):
        ga=[tuple(a+k*u for a,u in zip(g,omitted_increment(2))) for g in (h,f)]
        assert all(discriminant(g)>0 for g in ga)
    print(f"q=2,m=1: crossing={Fraction(-g0,slope)}, both discriminants positive at all {cap+1} choices.")
    for name,m,b,counts in [
        ('M1',72616,42184423653169000000,(0,5)),
        ('M2',72615,42183847089113000000,(4,1))]:
        # The number of retained blocks drops by 576564056000000 at this deletion.
        cap,h,f,g0,slope=local_data(17,m)
        k=cap-b
        actual=gamma(17,m,b)
        dh,df=map(discriminant,actual)
        assert dh and df and min(*actual[0],*actual[1])>0
        assert (4*int(dh>0),1+4*int(df>0))==counts
        assert df-dh==g0+k*slope
        print(f"{name}: m={m}, retained={b}, omitted={k}, real roots (H,F)={counts}.")


if __name__=="__main__":
    main()
