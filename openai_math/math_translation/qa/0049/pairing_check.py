#!/usr/bin/env python3
"""Exact sample check of equation (pairing), with omega^2 + omega + 1 = 0.

For a+b*omega of norm p, integers represent all classes modulo this prime.
Each coefficient of zeta_p^k is stored as an integer pair in the basis (1,omega).
Run with Python 3.8+; JSON goes to standard output.
"""

import json
from math import isqrt

LIMIT = 1000
ROOTS = ((1, 0), (0, 1), (-1, -1))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def is_prime(p):
    return p >= 2 and all(p % q for q in range(2, isqrt(p) + 1))


def primary_pair(p):
    # 4N(a+b*omega)=3a^2+(a-2b)^2=3b^2+(b-2a)^2.
    radius = isqrt(4 * p // 3)
    candidates = [
        (a, b)
        for a in range(-radius, radius + 1)
        for b in range(-radius, radius + 1)
        if a % 3 == 1 and b % 3 == 0 and a*a - a*b + b*b == p
    ]
    require(len(candidates) == 2, (p, "number of primary generators", candidates))
    pi = next(z for z in candidates if z[1] > 0)
    conjugate = (pi[0] - pi[1], -pi[1])
    require(conjugate in candidates, (p, "missing conjugate", pi))
    return pi, conjugate


def gauss_row(p, prime):
    a, b = prime
    # omega mod (a+b*omega) is the root of x^2+x+1 satisfying a+bx=0.
    root = -a * pow(b, -1, p) % p
    require((root*root + root + 1) % p == 0 and root != 1, (p, prime, "root"))
    symbol = dict(zip((1, root, root*root % p), ROOTS))
    # Tr(v/pi)=Tr(v*conj(pi))/p.  On the integral basis 1,omega the
    # numerator has coefficients 2a-b and 2b-a.
    trace = (2*a - b) % p
    require(trace * root % p == (2*b - a) % p, (p, prime, "trace of omega"))
    conjugate_residue = (a - b - b*root) % p
    require(trace == conjugate_residue, (p, prime, "conjugate residue"))
    require(pow(trace, (p-1)//3, p) == 1, (p, prime, "trace not a cube"))
    row = [(0, 0)] * p
    for v in range(1, p):
        row[trace*v % p] = symbol[pow(v, (p-1)//3, p)]
    return row, root, trace


def check_split_prime(p):
    pi, bar = primary_pair(p)
    left, root, trace = gauss_row(p, pi)
    right, root_bar, trace_bar = gauss_row(p, bar)
    require(root_bar == root*root % p and trace_bar == trace, (p, "prime conjugacy"))
    cubes = [0] * p
    for x in range(p):
        cubes[pow(x, 3, p)] += 1
    for k, rhs in enumerate(cubes):
        # Complex conjugation sends omega to -1-omega and zeta_p^k to zeta_p^(-k).
        ca, cb = left[-k % p]
        require(right[k] == (ca-cb, -cb), (p, k, "Gauss sum conjugacy"))
        a, b = left[k]
        c, d = right[k]
        # For degree < p, the constant vector -1 is -Phi_p(zeta_p) = 0.
        require((a+c-rhs, b+d) == (-1, 0), (p, k, "pairing coefficients"))
    return {
        "p": p, "pi": list(pi), "conjugate_pi": list(bar),
        "omega_mod_pi": root, "omega_mod_conjugate_pi": root_bar,
        "trace_coefficient_mod_p": trace,
    }


def main():
    results = [check_split_prime(p) for p in range(2, LIMIT+1) if p % 3 == 1 and is_prime(p)]
    print(json.dumps({
        "equation": "sqrt(p)*(G(pi)+G(conjugate(pi))) = sum_{x mod p} zeta_p^(x^3)",
        "range": "all rational primes p <= 1000 with p = 1 mod 3",
        "split_prime_count": len(results),
        "primary_prime_count": 2*len(results),
        "checked_zeta_p_coefficient_count": sum(z["p"] for z in results),
        "basis": "Z[omega] with 1,omega; pi=a+b*omega has pi=1 mod 3",
        "exact_difference_after_clearing_sqrt_p": "-Phi_p(Z), before evaluation at Z=zeta_p",
        "checks": ["both primary prime generators", "two trace basis coefficients",
                   "trace coefficient is conjugate(pi) mod pi and is cubic",
                   "complex conjugacy of the two rows", "coefficientwise pairing"],
        "prime_records": results,
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
