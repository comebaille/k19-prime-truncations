#!/usr/bin/env python3
"""Tiny exact checks for the finite algebra of the K19 proof.

This does not test the asymptotic or invoke the distribution theorem.
"""
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, lcm, prod


PRIMES = (3, 5, 7, 11, 13)


def verify_selberg(h, cutoff, X):
    factors = {
        prod(ps): ps
        for k in range(len(PRIMES) + 1)
        for ps in combinations(PRIMES, k)
    }
    divisor_support = [d for d in sorted(factors) if d <= cutoff]
    nu_p = {p: len({0, -h % p}) for p in PRIMES}
    nu = {d: prod(nu_p[p] for p in ps) for d, ps in factors.items()}
    g = {d: Fraction(nu[d], d) for d in factors}
    w = {
        d: prod((Fraction(nu_p[p], p - nu_p[p]) for p in ps), start=Fraction(1))
        for d, ps in factors.items()
    }
    mu = {d: (-1) ** len(ps) for d, ps in factors.items()}
    G = sum(w[d] for d in divisor_support)
    y = {d: mu[d] * w[d] / G for d in divisor_support}
    lam = {
        d: sum(mu[e // d] * y[e] for e in divisor_support if e % d == 0) / g[d]
        for d in divisor_support
    }
    assert lam[1] == 1 and all(abs(x) <= 1 for x in lam.values())
    main = sum(lam[d] * lam[e] * g[lcm(d, e)]
               for d in divisor_support for e in divisor_support)
    assert main == sum(y[d] ** 2 / w[d] for d in divisor_support) == Fraction(1) / G
    for d in {lcm(d, e) for d in divisor_support for e in divisor_support}:
        count = sum(r * (r + h) % d == 0 for r in range(1, X + 1))
        assert abs(count - X * g[d]) <= nu[d]
    squared_sum = Fraction(0)
    survivor_count = 0
    for r in range(1, X + 1):
        banned = r * (r + h)
        weight = sum(lam[d] for d in divisor_support if banned % d == 0)
        survives = all(banned % p for p in PRIMES)
        if survives:
            assert weight == 1
            survivor_count += 1
        squared_sum += weight ** 2
    assert survivor_count <= squared_sum <= X / G + cutoff ** 4


def sieve(n):
    prime = bytearray([1]) * (n + 1)
    prime[0:2] = b'\x00\x00'
    for p in range(2, isqrt(n) + 1):
        if prime[p]:
            prime[p*p:n+1:p] = bytes((n - p*p) // p + 1)
    return prime


def verify_lifting(b, i, ip, j):
    coarse, fine = b**i, b**ip
    y, x = b**(j - 1), b**j
    H = x - y
    prime = sieve(x)
    count_coarse = [0] * coarse
    count_fine = [0] * fine
    for p in range(y, x):
        if prime[p]:
            count_coarse[p % coarse] += 1
            count_fine[p % fine] += 1
    phi_coarse = sum(gcd(a, coarse) == 1 for a in range(coarse))
    phi_fine = sum(gcd(a, fine) == 1 for a in range(fine))
    assert phi_fine == (fine // coarse) * phi_coarse
    for a in range(coarse):
        if gcd(a, coarse) == 1:
            lift = list(range(a, fine, coarse))
            assert len(lift) == fine // coarse
            assert all(gcd(r, fine) == 1 for r in lift)
            assert sum(count_fine[r] for r in lift) == count_coarse[a]
            assert sum(Fraction(H, phi_fine) for _ in lift) == Fraction(H, phi_coarse)
    return phi_coarse


if __name__ == '__main__':
    shifts = (1, 2, 6, 30, 210, 10**11 + 39)
    cutoffs = (6, 35, 100, 250)
    for h in shifts:
        for D in cutoffs:
            verify_selberg(h, D, 173)
    print(f'{len(shifts) * len(cutoffs)} cas Selberg rationnels : inversion, lambda_1=1, '
          'bornes des poids, terme principal 1/G et erreurs CRT exactes.')
    levels = ((2, 1, 3, 6), (3, 2, 3, 5), (6, 1, 3, 4), (10, 2, 3, 4))
    checked = sum(verify_lifting(*level) for level in levels)
    print(f'{checked} classes réduites : partition et terme principal exacts, '
          'bases 2, 3, 6 et 10.')
    print('Contrôles finis : aucune estimation asymptotique utilisée ni déduite.')
