#!/usr/bin/env python3
"""Compare M0 of the deletion chain and the noninterlacing comparison witness.

Run beside the previously supplied verify.py, or set PYTHONPATH accordingly.
Exact integer and rational arithmetic; Python standard library only.
"""
from verify import expand_gamma, gamma_pair, incidence_pair, sturm_count


def check(label, markers, blocks, interlacing):
    h, f = gamma_pair(17, markers, blocks)
    a, b, c = h
    d, e, g = f
    assert a == d
    u, v = e-b, g-c
    assert min(a,b,c,u,v)>0
    dh, df = b*b-4*a*c, e*e-4*a*g
    score = a*v*v - b*u*v + c*u*u
    assert dh > 0 and df > 0
    if interlacing:
        assert score < 0
    else:
        assert score > 0
    H, F = incidence_pair(markers, blocks)
    assert H == expand_gamma(h,4) and F == expand_gamma(f,5)
    assert sturm_count(H)==4 and sturm_count(F)==5
    print(f"{label}: m={markers}, b={blocks}")
    print(f"  Delta_H={dh}\n  Delta_F={df}\n  J={score}")
    print("  Strict interlacing." if interlacing else "  Even weak interlacing fails.")


if __name__ == "__main__":
    check("M0 (original deletion chain)", 72617,42184423653169000000,True)
    check("M (comparison witness)",72616,42184423653117790794,False)
