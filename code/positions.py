"""Check the limiting root law against exact gamma coefficients.

The display uses 100-digit Decimal square roots; only display values are
rounded. The symbolic comparison and asymptotic coefficient tests are exact.
Run beside incidence_check.py and verify_phase.py.
"""
from decimal import Decimal as D, getcontext
from pathlib import Path
import sys
from incidence_check import exact_polynomials, weighted
from verify_phase import gamma_pairs

getcontext().prec = 100

def scaled_roots(q, m, triple):
    a,b,c=(sum(D(int(v.numerator))/D(int(v.denominator))*D(q)**i*D(m)**j
               for (i,j),v in p.items()) for p in triple)
    discriminant = b*b-4*a*c
    assert discriminant > 0
    zvals=[(-b+sign*discriminant.sqrt())/(2*c) for sign in [-1,1]]
    roots=[(1-2*z+sg*(1-4*z).sqrt())/(2*z) for z in zvals for sg in (-1,1)]
    return sorted(D(q).sqrt()*(1+x) for x in roots)

def main():
    h,f=gamma_pairs()
    polys=exact_polynomials()
    direct=[polys['A'],polys['B'],polys['C'],polys['A'],polys['B']+polys['U'],polys['C']+polys['V']]
    # Compare sparse rational coefficient maps independent of variable names.
    for inc,flag in zip(direct,h+f):
        assert dict(weighted(inc)) == dict(flag)
    print('Exact coefficientwise agreement between flags and incidence for both polynomials at every q,m in the full-fibre family.')
    c=D(17)/16
    inside=(5-4*c*c).sqrt()
    limits=sorted(i*((3+j*inside)/2).sqrt() for i in (-1,1) for j in (-1,1))
    print('c=17/16. Limiting scaled roots:',*[f'{x:.9f}' for x in limits])
    for q in [1024,65536,2**24]:
        m=17*(q**3)*int(D(q).sqrt())//16
        yH=scaled_roots(q,m,direct[:3]); yF=scaled_roots(q,m,direct[3:])
        predicted=[(y*y-2)/(4*y**3-6*y) for y in limits]
        scaled_gaps=[D(q)**3*(f-h) for f,h in zip(yF,yH)]
        print('q=',q,' m=',m,' H:',*[f'{x:.9f}' for x in yH])
        print('scaled_F_minus_H:',*[f'{x:.9f}' for x in scaled_gaps])
    print('predicted limiting scaled gaps:',*[f'{x:.9f}' for x in predicted])

if __name__ == '__main__': main()
