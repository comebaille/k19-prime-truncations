"""Finite exact regression: v1 Def 1.1 at base 10, population 0,...,999."""
from collections import Counter
from fractions import Fraction
from math import isqrt

def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

def prime_suffixes(n, base, digits):
    return [r for i in range(1, digits + 1)
            if (r := n % (base ** i)) >= base ** (i - 1) and is_prime(r)]

counts = Counter(len(prime_suffixes(n, 10, 3)) for n in range(1000))
assert counts == {0: 464, 1: 358, 2: 139, 3: 39}
mean = Fraction(sum(k * m for k, m in counts.items()), 1000)
variance = sum(m * (k - mean) ** 2 for k, m in counts.items()) / 1000
assert mean == Fraction(753, 1000)
assert variance == Fraction(697991, 1000000)
assert prime_suffixes(103, 10, 3) == [3, 103]
print(f"histogram = {dict(sorted(counts.items()))}; mean = {mean}; variance = {variance}; suffixes(103) = [3, 103]")
