"""Certify the three full-fibre first sign changes at q=17 by an exhaustive scan."""
from verify_field_threshold import at_field, value
from verify_phase import gamma_pairs


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    q = 17
    (a, b, c), (af, bf, cf) = gamma_pairs()
    assert a == af
    u, v = bf - b, cf - c
    profiles = (
        (a*v*v-b*u*v+c*u*u, 59644, 1),
        (bf*bf-4*a*cf, 61775, -1),
        (b*b-4*a*c, 61777, -1),
    )
    coeffs = [at_field(poly, q) for poly in (a,b,c,u,v)]
    for m in range(q**4 + 1):
        assert all(value(p, m)>0 for p in coeffs)
    for poly, first, terminal_sign in profiles:
        coeffs = at_field(poly, q)
        for m in range(q**4 + 1):
            sign = terminal_sign if m >= first else -terminal_sign
            assert sign * value(coeffs, m) > 0
    print("q=17: checked all 83,522 label counts; first J>0: 59644, DF<0: 61775, DH<0: 61777.")


if __name__ == "__main__":
    main()
