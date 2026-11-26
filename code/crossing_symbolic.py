"""Slope positivity and the first correction to the formal crossover.

Run next to crossing.py with Python 3.9+ and SymPy 1.14. The flag counts
are polynomial in m of degree at most four: the largest proper flat
contains at most four free labels. Multiplying a one-block correction
by m*q**12 introduces at most linear dependence on the number of labels.
"""
from math import factorial
import sympy
from sympy import QQ
from sympy.polys.rings import ring
from crossing import gamma, omitted_increment

R, q, m = ring("q,m", QQ)


def full_block_gamma():
    samples = []
    for labels in range(5):
        h,f=gamma(q,labels,labels*q**12)
        samples.append(h+f)
    coefficients=[]
    for column in zip(*samples):
        diffs=list(column)
        falling=R.one
        p=R.zero
        for j in range(5):
            p+=falling*diffs[0]/QQ(factorial(j))
            falling*=m-j
            diffs=[y-x for x,y in zip(diffs,diffs[1:])]
        coefficients.append(p)
    return coefficients


def scaled_coeff(p, degree):
    # In the returned one-variable polynomial the second ring variable
    # denotes s=m/r^7, and q=r^2.
    return sum((a*m**j for (i,j),a in p.items() if 2*i+7*j==degree), R.zero)


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    a,b,c,af,bf,cf=full_block_gamma()
    assert a==af
    u,v = bf-b,cf-c
    delta_a,delta_b,_=omitted_increment(q)
    g0=u*(2*b+u)-4*a*v
    slope=2*delta_b*u-4*delta_a*v
    assert (slope.degree(0),slope.degree(1))==(24,3)
    # q=2+x, m=q^4*y/(1+y); multiply by (1+y)^3. All coefficients
    # are positive, including those at x=0 and highest y-degree.
    transformed=R.zero
    x,y=q,m
    for (i,j),a_ij in slope.items():
        transformed+=a_ij*(2+x)**(i+4*j)*y**j*(1+y)**(3-j)
    assert len(transformed)==100 and min(transformed.values())==6
    assert transformed[(0,0)]>0 and transformed[(0,3)]>0
    for p,degree,top,next_term in [(slope,48,6,0),(g0,78,-2,-4*m)]:
        assert max(2*i+7*j for i,j in p)==degree
        assert scaled_coeff(p,degree)==top
        assert scaled_coeff(p,degree-1)==next_term
    print(f"SymPy {sympy.__version__}. S(q,m): degrees (24,3).")
    print("After the nonnegative-orthant substitution: 100 positive coefficients, minimum 6.")
    print("Endpoint row at x=0:",[int(transformed[(0,j)]) for j in range(4)])
    print("At q=r^2, m=s*r^7: S/r^48 = 6 + O(r^-2); G(0)/r^78 = -2 - 4*s/r + O(r^-2).")
    print("Thus omega_cross/q^15 = 1/3 + 2*s/(3*sqrt(q)) + O(1/q), uniformly for bounded s.")


if __name__=="__main__":
    main()
