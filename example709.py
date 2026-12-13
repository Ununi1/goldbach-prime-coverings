"""Exact lower-bound witness for the odd-prime residue covering at y = 59.

This script uses integer arithmetic and the Python standard library only.
The search procedure and all solver output are unnecessary for the checks.
"""
from math import isqrt, prod, gcd
import json


def prime(n):
    return n > 1 and all(n % k for k in range(2, isqrt(n) + 1))


def verify():
    residues = {3: 2, 5: 2, 7: 6, 11: 10, 13: 8, 17: 11, 19: 8, 23: 15,
                29: 19, 31: 3, 37: 2, 41: 31, 43: 34, 47: 3, 53: 52, 59: 35}
    assert list(residues) == [p for p in range(3, 60) if prime(p)]
    assert all(0 < r < q for q, r in residues.items())
    targets = [p for p in range(3, 710) if prime(p)]
    hits = {p: [q for q, r in residues.items() if p != q and p % q == r]
            for p in targets}
    assert targets[-2:] == [701, 709]
    assert [p for p in targets if not hits[p]] == [709]
    by_factor = {q: [p for p in targets if q in hits[p]] for q in residues}

    # Add the parity condition n = 0 mod 2, then use the Chinese remainder theorem.
    modulus = 2 * prod(residues)
    a = sum((modulus // q) * pow(modulus // q, -1, q) * r
            for q, r in residues.items()) % modulus
    assert a > 709 + 59 and a % 2 == 0
    assert all(a % q == r for q, r in residues.items())
    assert gcd(a - 709, modulus) == 1
    # The first two positive lifts have composite complements to 709.
    for i, d in enumerate([239, 133187]):
        x = a + i * modulus - 709
        assert 1 < d < x and x % d == 0

    n = a + 2 * modulus
    for p in targets[:-1]:
        d = hits[p][0]
        assert 1 < d < n - p and (n - p) % d == 0
    assert n % 2 == 0 and n - 2 > 2
    # A Lucas primality certificate for P = n - 709.
    # For every prime divisor r of P, the order of 3 modulo r is P - 1.
    # Therefore r >= P, certifying primality without probabilistic tests.
    P = n - 709
    factors = [2, 3, 13, 14437, 304063, 16290119519]
    assert P > 1 and prod(factors) == P - 1 and all(prime(q) for q in factors)
    assert pow(3, P - 1, P) == 1
    assert all(gcd(pow(3, (P - 1) // q, P) - 1, P) == 1 for q in factors)
    return dict(y=59, strict_reach=701, first_missed=709,
                covered_odd_primes=len(targets)-1, residues=residues,
                crt_modulus=str(modulus), least_positive_crt_lift=str(a),
                prior_complement_divisors=[239, 133187],
                first_lift_with_709_minimal=str(n), complement=str(P),
                lucas_base=3, factors_of_complement_minus_one=factors,
                targets_by_modulus=by_factor)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions when checking the certificate.")
    print(json.dumps(verify(), indent=2))
