#!/usr/bin/env python3
"""Checks of the Reciprocity statements from the definitions, in exact integer arithmetic.

The symbol qres(c, d) is computed literally as in Reciprocity/Symbol.lean: 0 if c | d, else the
element u of {1, i, -1, -i} with c | d^Q - u, Q = (N(c) - 1)/4, else 0. Gaussian integers are pairs
of Python integers; c | x is tested by x * conj(c) = 0 modulo N(c) componentwise.

For every prime p = 1 mod 4 below BOUND1 and every pi = a + bi with a^2 + b^2 = p and b even (both
signs of a and b): qres_euler (at sample d), qres_mul (sample pairs), qres_neg_one, jacobiSum_qchar
(the Jacobi sum of n -> qres(pi, n) is +-pi), and, when a = 3 mod 4, qres_a and qres_a_pinned
(p = 5 mod 8). For every prime q < BOUND2, q != p: qres_inert (q = 3 mod 4) and qres_split
(q = 1 mod 4, at every lambda = c + di with c^2 + d^2 = q). For primary pi: qres_one_add_gi and
qres_two. qres_reciprocity for every ordered pair of distinct primary primes: degree one of norm below
BOUND1, and -q for q = 3 mod 4 prime below BOUND2. gaussSum_quadraticChar for every odd prime below
BOUND1, in double precision (tolerance 1e-8).

Usage: python3 numerics/reciprocity_check.py [bound1] [bound2]
"""

import cmath
import math
import sys

BOUND1 = int(sys.argv[1]) if len(sys.argv) > 1 else 400
BOUND2 = int(sys.argv[2]) if len(sys.argv) > 2 else 120

def is_prime(m):
    return m > 1 and all(m % k for k in range(2, int(m ** 0.5) + 1))

def mul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])

def sub(x, y):
    return (x[0] - y[0], x[1] - y[1])

def norm(x):
    return x[0] * x[0] + x[1] * x[1]

def conj(x):
    return (x[0], -x[1])

def dvd(c, x):
    n = norm(c)
    y = mul(x, conj(c))
    return y[0] % n == 0 and y[1] % n == 0

def reduce(x, c):
    # reduce modulo N(c) componentwise; N(c) is a multiple of c, so the class mod c is unchanged
    n = norm(c)
    return (x[0] % n, x[1] % n)

def powmod(x, e, c):
    r, b = (1, 0), reduce(x, c)
    while e:
        if e & 1:
            r = reduce(mul(r, b), c)
        b = reduce(mul(b, b), c)
        e >>= 1
    return r

UNITS = [(1, 0), (0, 1), (-1, 0), (0, -1)]
GI = (0, 1)

def gpow(x, e):
    r = (1, 0)
    for _ in range(e):
        r = mul(r, x)
    return r

def qres(c, d):
    if dvd(c, d):
        return (0, 0)
    Q = (norm(c) - 1) // 4
    t = powmod(d, Q, c)
    for u in UNITS:
        if dvd(c, sub(t, u)):
            return u
    return (0, 0)

def two_squares(p):
    return [(a, b) for a in range(-p, p + 1) for b in range(-p, p + 1) if a * a + b * b == p]

counts = {}
def ok(name, cond):
    counts.setdefault(name, [0, 0])
    counts[name][0] += 1
    if not cond:
        counts[name][1] += 1
        print("FAIL", name)

primes_p = [p for p in range(5, BOUND1) if is_prime(p) and p % 4 == 1]
primes_q = [q for q in range(3, BOUND2) if is_prime(q)]
SAMPLE = [(2, 0), (3, 0), (1, 1), (2, 5), (-7, 3), (11, -4)]

for p in primes_p:
    Q = (p - 1) // 4
    for (a, b) in two_squares(p):
        if b % 2:
            continue
        pi = (a, b)
        for d in SAMPLE:
            ok("qres_euler", dvd(pi, sub(powmod(d, Q, pi), qres(pi, d))))
        for d in SAMPLE:
            for d2 in SAMPLE[:3]:
                ok("qres_mul", qres(pi, mul(d, d2)) == mul(qres(pi, d), qres(pi, d2)))
        ok("qres_neg_one", qres(pi, (-1, 0)) == gpow((-1, 0), Q))
        chi = [qres(pi, (n, 0)) for n in range(p)]
        J = (0, 0)
        for x in range(p):
            t = mul(chi[x], chi[(1 - x) % p])
            J = (J[0] + t[0], J[1] + t[1])
        ok("jacobiSum_qchar", J == pi or J == (-a, -b))
        if a % 4 == 3:
            val = mul(gpow((-1, 0), Q), gpow(GI, (a * a - 1) // 4))
            ok("qres_a", qres(pi, (a, 0)) == val)
            if p % 8 == 5:
                ok("qres_a_pinned", qres(pi, (a, 0)) == gpow(GI, Q + 1))
        for q in primes_q:
            if q == p:
                continue
            if q % 4 == 3:
                lhs = mul(qres(pi, (q, 0)), qres(pi, (-1, 0)))
                ok("qres_inert", lhs == qres((q, 0), pi))
            elif q % 4 == 1:
                for (c, d) in two_squares(q):
                    rhs = mul(qres((c, d), pi), qres((c, -d), pi))
                    ok("qres_split", qres(pi, (q, 0)) == rhs)

def ipow(k):
    return gpow(GI, k % 4)

# supplements, for primary pi
for p in primes_p:
    for (a, b) in two_squares(p):
        if b % 2 == 0 and (a + b) % 4 == 1:
            ok("qres_one_add_gi", qres((a, b), (1, 1)) == ipow((a - b - b * b - 1) // 4))
            ok("qres_two", qres((a, b), (2, 0)) == ipow((a * b) // 2))

# the full law: all primary primes of norm below BOUND1 (degree one) or -q, q = 3 mod 4, q < BOUND2
primary = []
for p in primes_p:
    for (a, b) in two_squares(p):
        if b % 2 == 0 and (a + b) % 4 == 1:
            primary.append(((a, b), p))
for q in primes_q:
    if q % 4 == 3:
        primary.append(((-q, 0), q * q))
for (pi, n1) in primary:
    for (mu, n2) in primary:
        if pi == mu:
            continue
        sign = gpow((-1, 0), ((n1 - 1) // 4) * ((n2 - 1) // 4))
        ok("qres_reciprocity", qres(pi, mu) == mul(qres(mu, pi), sign))

# the sign of the quadratic Gauss sum, floating point
for p in range(3, BOUND1):
    if not is_prime(p):
        continue
    g = sum((1 if pow(t, (p - 1) // 2, p) == 1 else -1) * cmath.exp(2j * math.pi * t / p)
            for t in range(1, p))
    target = math.sqrt(p) if p % 4 == 1 else 1j * math.sqrt(p)
    ok("gaussSum_quadraticChar", abs(g - target) < 1e-8)

print(f"primes p = 1 mod 4 with 5 <= p < {BOUND1}: {len(primes_p)}; primes q < {BOUND2}: {len(primes_q)}")
for name in ["qres_euler", "qres_mul", "qres_neg_one", "jacobiSum_qchar", "qres_inert",
             "qres_split", "qres_a", "qres_a_pinned", "qres_one_add_gi", "qres_two",
             "qres_reciprocity", "gaussSum_quadraticChar"]:
    n, f = counts.get(name, [0, 0])
    print(f"{name}: {n} instances, {f} failures")
