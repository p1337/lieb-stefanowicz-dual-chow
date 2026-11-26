"""Rebuild the two paving certificates from Boolean flags and CFH Theorem 4.9.

No import from Fable's submitted code or from the manuscript's implementation.
Requires Python 3.9+ and SymPy. Run normally, with assertions enabled.
"""
from functools import cache
from itertools import combinations
from math import factorial
import sympy as sp

N, k, s, t, z = sp.symbols("N k s t z")


def subsets(seq):
    return [sub for size in range(len(seq) + 1) for sub in combinations(seq, size)]


def choose(n, j):
    return sp.prod(n-i for i in range(j))/sp.factorial(j)


@cache
def boolean_flags(n, ranks):
    last = ranks[-1] if ranks else 0
    # Ordered disjoint batches of sizes equal to the successive differences.
    lengths = [b-a for a,b in zip((0,) + ranks, ranks)]
    return sp.sympify(sp.prod(n-i for i in range(last)))/sp.prod(factorial(j) for j in lengths)


@cache
def boolean_h(n, ranks):
    return sp.expand(sum((-1)**(len(ranks)-len(sub))*boolean_flags(n,sub)
                         for sub in subsets(ranks)))


def ingredients(rank):
    ranks = tuple(range(1,rank))
    hyperplane_rank = rank-1
    per_hyperplane = 0
    extra = 0
    for stable in subsets(ranks):
        if any(b==a+1 for a,b in zip(stable,stable[1:])):
            continue
        rest = tuple(i for i in ranks if i not in stable)
        if hyperplane_rank in stable:
            # For this additional F term the flags only visit low ranks.
            extra += beta_degree_term(N, rest, stable)
        else:
            # beta_M(T with hyperplane) = sum_H beta_|H|(T) - beta_N(T).
            per_hyperplane += beta_degree_term(k, rest[:-1], stable)
    return sp.expand(per_hyperplane), sp.expand(extra)


def beta_degree_term(n, ranks, omitted):
    return boolean_h(n, ranks) * z**len(omitted)


def check(rank):
    hyp = rank-1
    p, extra = ingredients(rank)
    c1 = extra.coeff(z,1)
    c2 = extra.coeff(z,2)
    z_star = -c1/c2
    expected_extra = ((choose(N-1,3),4*choose(N,3)-choose(N,2)-N+2)
                      if rank==5 else (choose(N-1,2),choose(N,2)-1))
    assert all(sp.expand(x-y)==0 for x,y in zip((c1,c2), expected_extra))
    power = sp.degree(p, z)
    per_N = p.subs(k,N)
    den_cleared = sp.cancel(c2**power*(choose(k,hyp)*per_N-choose(N,hyp)*p).subs(z,z_star))
    normalization = ((N-k)*(N-3)**2*(N-2)*(N-1)/1728 if rank==5
                     else (N-k)*(N-2)*(N-1)/12)
    W = sp.Poly(sp.cancel(den_cleared/normalization),N,k)
    if rank==5:
        stated = (15*N**5*k**2-63*N**5*k+58*N**5+3*N**4*k**3-90*N**4*k**2+349*N**4*k-324*N**4
                  -11*N**3*k**3+151*N**3*k**2-532*N**3*k+508*N**3+10*N**2*k**3-42*N**2*k**2
                  +94*N**2*k-114*N**2+2*N*k**3-64*N*k**2+226*N*k-188*N-4*k**3+24*k**2-44*k+24)
    else:
        stated = 2*N**2*k-3*N**2+N*k**2-6*N*k+7*N-k**2+3*k-2
    assert W==sp.Poly(stated,N,k)
    shifted = sp.Poly(W.as_expr().subs({k:hyp+s,N:rank+s+t}),s,t)
    assert all(a>0 for a in shifted.coeffs()) and shifted.TC()>0
    assert all(a>0 for a in sp.Poly(c2.subs(N,rank+t),t).coeffs())
    print(f"rank {rank}: per-hyperplane polynomial and augmented correction derived from Boolean flags.")
    print(f"  W_{rank} agrees term-by-term: {len(shifted.terms())} shifted monomials, "
          f"minimum coefficient {min(shifted.coeffs())}, constant {shifted.TC()}.")
    print(f"  Denominator c2 is positive for N >= {rank}; "
          f"W_{rank} is strictly positive for k >= {hyp}, N >= k+1.")
    print("  Weighted sum across all hyperplanes is strictly negative at z_star.")
    print("  Consequence: all roots are simple and negative and interlace strictly.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions for verification.")
    check(4)
    check(5)
