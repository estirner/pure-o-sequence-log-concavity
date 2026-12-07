#!/usr/bin/env python3
"""Independent cross-check of search3.c on small socle degrees.

This enumerates every set of T distinct degree-e monomials in x, y, z that uses all three
variables, with no symmetry reduction, computes each h-vector by inclusion-exclusion with
its own divisor counter, and collects the distinct h-vectors that are not log-concave.
It then runs search3 on the same (T, e) and requires the same set of h-vectors.

usage: crosscheck_search.py path/to/search3 T emin emax
"""
import subprocess
import sys
from itertools import combinations


def monomials(e):
    return [(a, b, e - a - b) for a in range(e + 1) for b in range(e + 1 - a)]


def ndiv(g, d):
    """Number of divisors of x^a y^b z^c of degree d, by direct count."""
    a, b, c = g
    n = 0
    for i in range(min(a, d) + 1):
        for j in range(min(b, d - i) + 1):
            if d - i - j <= c:
                n += 1
    return n


def python_nonlc(T, e):
    cache = {}

    def counts(g):
        if g not in cache:
            cache[g] = [ndiv(g, d) for d in range(e + 1)]
        return cache[g]

    found = set()
    for S in combinations(monomials(e), T):
        if not all(any(g[v] for g in S) for v in range(3)):
            continue
        h = [0] * (e + 1)
        for k in range(1, T + 1):
            sign = 1 if k % 2 else -1
            for sub in combinations(S, k):
                gcd = tuple(min(x[v] for x in sub) for v in range(3))
                c = counts(gcd)
                for d in range(e + 1):
                    h[d] += sign * c[d]
        if any(h[i - 1] * h[i + 1] > h[i] ** 2 for i in range(1, e)):
            found.add(tuple(h))
    return found


def c_nonlc(exe, T, e):
    out = subprocess.run([exe, str(T), str(e), str(e), "100000000"], check=True,
                         capture_output=True, text=True).stdout
    found = set()
    for line in out.splitlines():
        if line.startswith("NONLC"):
            found.add(tuple(int(x) for x in line.split(" h: ")[1].split()))
    return found


def main():
    exe, T, emin, emax = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    bad = 0
    for e in range(emin, emax + 1):
        p, c = python_nonlc(T, e), c_nonlc(exe, T, e)
        same = p == c
        bad += not same
        print("T=%d e=%d: python %d, search3 %d distinct non-log-concave h-vectors: %s"
              % (T, e, len(p), len(c), "same" if same else "DIFFERENT"))
        sys.stdout.flush()
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
