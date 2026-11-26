#!/usr/bin/env python3
"""Independent exact audit for the Lieb–Stefanowsche research note.

Python >=3.9 and SymPy. Run: python3 audit_block_and_roots.py
Does not import any other project code. Counts flags from the bottom up,
using successive quotient spaces and unused label sets. Davis's published
numbers are a comparison target; no target is used to construct a polynomial.
"""
from functools import cache
from itertools import combinations, product
from math import comb, prod
import platform

import sympy as sp

Q, X = sp.symbols("q x")
RANKS = (1, 2, 3, 4)


def subsets(values):
    for size in range(len(values) + 1):
        yield from combinations(values, size)


@cache
def gaussian(d, i, q):
    """Count i-spaces in a d-space, via the quotient product."""
    numerator = prod(q**(d-k) - 1 for k in range(i))
    denominator = prod(q**(i-k) - 1 for k in range(i))
    if isinstance(q, int):
        value, remainder = divmod(numerator, denominator)
        assert remainder == 0
        return value
    return sp.cancel(sp.sympify(numerator)/denominator)


@cache
def flag_count(d, t, ranks, q):
    gaps = [b-a for a, b in zip((0,) + ranks, ranks)]
    count = 0
    for label_gaps in product(*(range(gap+1) for gap in gaps)):
        unused_dim, unused_labels = d, t
        choices = 1
        for gap, labels in zip(gaps, label_gaps):
            dim = gap-labels
            if dim > unused_dim or labels > unused_labels:
                choices = 0
                break
            choices *= gaussian(unused_dim, dim, q)*comb(unused_labels, labels)
            unused_dim -= dim
            unused_labels -= labels
        count += choices
    return count


def block_change(ranks, q):
    if 4 not in ranks:
        return 0
    T = ranks[:-1]
    return (flag_count(4, 1, T, q) - flag_count(4, 0, T, q)
            - gaussian(4, 3, q)*flag_count(3, 1, T, q))


def gamma_tuples(alpha):
    # CFH Theorem 4.9. Subset inversion is linear, so it applies also to delta.
    beta = {s: sum((-1)**(len(s)-len(t))*alpha[t] for t in subsets(s))
            for s in subsets(RANKS)}
    result = []
    for allowed in (RANKS[:-1], RANKS):
        coefficients = [0, 0, 0]
        for s in subsets(allowed):
            if all(b > a+1 for a, b in zip(s, s[1:])):
                complement = tuple(i for i in RANKS if i not in s)
                coefficients[len(s)] += beta[complement]
        result.append(tuple(coefficients))
    return tuple(result)


def expanded(gamma, degree):
    return sp.Poly(sum(g*X**j*(1+X)**(degree-2*j)
                       for j, g in enumerate(gamma)), X)


def check_single_block():
    h, f = gamma_tuples({s: block_change(s, Q) for s in subsets(RANKS)})
    a = Q**6
    d = Q**2*(7*Q**4+5*Q**3+7*Q**2+5*Q+2)
    e = 2*Q*(6*Q**5+6*Q**4+9*Q**3+7*Q**2+4*Q+1)
    target = sp.Poly(-a*(1+X**4)-d*(X+X**3)-e*X**2, X)
    assert expanded(h, 4) == target
    assert expanded(f, 5) == target*sp.Poly(1+X, X)
    print("Single-block identities H(b+1)-H(b)=L and F(b+1)-F(b)=(1+x)L: exact in Z[q,x].")
    print("L coefficients in ascending x:", [sp.factor(target.nth(i)) for i in range(5)])


def at(q, m, b):
    assert 0 <= m <= q**4 and 0 <= b <= m*q**12
    return gamma_tuples({s: flag_count(8, m, s, q) + b*block_change(s, q)
                         for s in subsets(RANKS)})


def discriminant(gamma):
    a, b, c = gamma
    return b*b-4*a*c


def check_davis():
    # Cinna Davis's original COUNTEREXAMPLE.md and verify_counterexample.py,
    # https://github.com/1337isnot1337/solved-conjectures/pull/326
    expected_h = (1367432169863264385040621589, 677031173160167651396287043,
                  85823997163784007690567699)
    expected_f = (1367432169863264385040621589, 677047053626088109460305403,
                  85827739133054463066849240)
    expected_delta = (-11062769241414341239970603495681493737981374532130995,
                      -11061733404916469626152098526056073213151599377977031)
    h, f = at(17, 17**4, 17**16)
    assert (h, f) == (expected_h, expected_f)
    assert (discriminant(h), discriminant(f)) == expected_delta
    print("Davis baseline (q,m,b) =", (17, 17**4, 17**16))
    print("  gamma H,F =", h, f)
    print("  gamma discriminants H,F =", expected_delta)


def isolate_pair(label, m, b, expected):
    gamma_h, gamma_f = at(17, m, b)
    h, f = expanded(gamma_h, 4), expanded(gamma_f, 5)
    combined = h*f
    assert combined.degree() == 9 and combined.gcd(combined.diff()).degree() == 0
    # Exact rational isolation of the product finds the joint order directly;
    # sign changes at the endpoints determine which polynomial owns each root.
    intervals = combined.intervals(eps=sp.Rational(1, 10**10))
    assert len(intervals) == 9
    order = []
    print(f"{label}: q=17, m={m}, b={b}")
    for (a, z), multiplicity in intervals:
        assert multiplicity == 1 and a <= z < 0
        if a == z:
            owners = [char for char, polynomial in (("H",h), ("F",f))
                      if polynomial.eval(a) == 0]
        else:
            assert all(polynomial.eval(t) != 0 for polynomial in (h,f) for t in (a,z))
            owners = [char for char, polynomial in (("H",h), ("F",f))
                      if polynomial.eval(a)*polynomial.eval(z) < 0]
        assert len(owners) == 1
        order.append(owners[0])
        print(f"  {owners[0]} {(a,z)}")
    assert "".join(order) == expected
    print("  increasing root order =", "".join(order))


def main():
    if not __debug__:
        raise SystemExit("Run Python without -O so all certificates are checked.")
    print("Python", platform.python_version(), "SymPy", sp.__version__)
    check_single_block()
    check_davis()
    isolate_pair("Original deletion-chain M0", 72617, 42184423653169000000, "FHFHFHFHF")
    isolate_pair("Comparison reported by Fable", 72616, 42184423653117790794, "FFHHFHHFF")
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
