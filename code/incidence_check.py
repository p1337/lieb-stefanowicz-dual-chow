"""Independent exact calculation from CFH Propositions 4.6 and 4.7.

The polynomial ring is QQ[q,m]. On each proper flat, compute the smaller
augmented polynomial recursively, then assemble the top polynomial. No flag
or gamma lookup tables enter the recursion. Run with Python 3.9+ and SymPy.
"""
from functools import cache
from math import comb, factorial
from sympy import QQ
from sympy.polys.rings import ring

R, q, m = ring("q,m", QQ)
S, u, c = ring("u,c", QQ)
ONE = R.one
ZERO = R.zero


@cache
def gaussian(n, k):
    if k < 0 or k > n:
        return ZERO
    if k == 0 or k == n:
        return ONE
    return gaussian(n-1, k-1) + q**k * gaussian(n-1, k)


def choose(t, k):
    if isinstance(t, int):
        return comb(t, k)
    result = ONE
    for j in range(k):
        result *= t-j
    return result.quo_ground(factorial(k))


def flat_counts(d, markers, layer):
    return {(i, layer-i): gaussian(d, i)*choose(markers, layer-i)
            for i in range(min(d, layer)+1)
            if not isinstance(markers, int) or layer-i <= markers}


def incidence(rank, flats):
    """Each record is rank, multiplicity and the lower augmented polynomial."""
    aug = [ZERO for _ in range(rank+1)]
    chow = [ZERO for _ in range(rank)]
    for layer, multiplicity, lower in flats:
        gap = rank-layer
        weight = (-1)**(gap+1) * multiplicity
        for i, coef in enumerate(lower):
            term = weight*coef
            for j in range(gap+1):
                aug[i+j] += term
                if j < gap:
                    chow[i+j] += term
    return chow, aug


@cache
def lower_aug(d, markers, rank):
    if rank == 0:
        return (ONE,)
    flats = ((j, count, lower_aug(i, t, j)) for j in range(rank)
             for (i, t), count in flat_counts(d, markers, j).items())
    return tuple(incidence(rank, flats)[1])


def full_fibre_pair():
    flats = []
    for layer in range(5):
        counts = flat_counts(8, m, layer)
        if layer == 4:
            b = m*q**12
            counts[4, 0] -= b
            counts[3, 1] -= b*gaussian(4, 3)
            counts[4, 1] = b
        for (i,t), count in counts.items():
            flats.append((layer,count,lower_aug(i, t, layer)))
    return incidence(5, flats)


def gamma(poly):
    degree = len(poly)-1
    a = poly[0]
    b = poly[1]-degree*a
    d = poly[2]-comb(degree, 2)*a-(degree-2)*b
    triple = (a,b,d)
    reconstructed = [sum((g*comb(degree-2*j, i-j)
                          for j,g in enumerate(triple) if j <= i <= degree-j), ZERO)
                     for i in range(degree+1)]
    assert reconstructed == poly
    return triple


def weighted(poly):
    """Substitute q=u², m=c u⁷ into an exact bivariate polynomial."""
    return sum((S(a)*u**(2*i+7*j)*c**j for (i,j),a in poly.items()), S.zero)


def coefficient(poly, degree):
    return sum((S(a)*c**j for (i,j),a in poly.items() if i == degree), S.zero)


def exact_polynomials():
    h,f = full_fibre_pair()
    a,b,d = gamma(h)
    a2,b2,d2 = gamma(f)
    assert a == a2
    nu,v = b2-b, d2-d
    dh,df = b**2-4*a*d, b2**2-4*a*d2
    return dict(A=a,B=b,C=d,U=nu,V=v,DH=dh,DF=df,J=a*v**2-b*nu*v+d*nu**2,
                delta_difference=df-dh)


def main():
    polys=exact_polynomials()
    expected={'A':(44,1),'B':(42,3),'C':(40,1+c**2),'U':(36,1),'V':(34,2),
              'DH':(84,5-4*c**2),'DF':(84,5-4*c**2),'J':(112,c**2-1),
              'delta_difference':(78,-2)}
    for name,(degree,leading) in expected.items():
        p=weighted(polys[name])
        assert p.degree(0)==degree and coefficient(p,degree)==leading
        print(f"{name}: u^{degree}, leading = {coefficient(p,degree)}; "
              f"next = {coefficient(p,degree-1)}")
    print("All weighted leading coefficients verified from the incidence recursions.")


if __name__ == "__main__":
    main()
