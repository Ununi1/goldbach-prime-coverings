"""Check the covering bounds by integer arithmetic alone. Python 3.10+."""
from pathlib import Path
from math import isqrt
import json


def check(test, why):
    if not test:
        raise ValueError(why)


def odd_primes(stop):
    return [n for n in range(3, stop + 1, 2)
            if all(n % d for d in range(2, isqrt(n) + 1))]


def verify(g):
    y, z, t = g["y"], g["z"], g["t"]
    ds, ps = odd_primes(y), odd_primes(t)
    check(ps[-2:] == [z, t], "endpoints must be consecutive odd primes")
    rs = g["residues"]
    check(ds == g["moduli"] and len(rs) == len(ds), "wrong modulus list")
    check(all(type(r) is int and 0 < r < d for d, r in zip(ds, rs)), "bad residue")
    missed = [p for p in ps if not any(p != d and p % d == r for d, r in zip(ds, rs))]
    check(missed == [t], "strict witness failed")

    # A leaf only needs a subset of the uncovered targets. Every target
    # omitted from the leaf has weight zero. Recompute all maxima from scratch.
    leaves = set()
    for row in g["leaves"]:
        fixed, weights = row["fixed"], row["weights"]
        check([d for d, r in fixed] == ds[:len(fixed)], "bad split order")
        check(all(type(r) is int and 0 <= r < d for d, r in fixed), "bad prefix")
        prefix = tuple(r for _, r in fixed)
        check(prefix not in leaves, "duplicate prefix")
        leaves.add(prefix)
        check(len(set(p for p, w in weights)) == len(weights), "duplicate target")
        check(all(type(p) is int and p in ps and type(w) is int and w > 0
                  and all(p % d != r for d, r in fixed) for p, w in weights),
              "target invalid or already covered")
        required = sum(w for _, w in weights)
        available = 0
        for d in ds[len(fixed):]:
            bins = [0] * d
            for p, w in weights:
                bins[p % d] += w
            available += max(bins)  # zero residue allowed
        check(available < required, f"no contradiction at {prefix}")

    # Expand only internal nodes. In particular, no hidden restriction to
    # nonzero choices is allowed when checking a relaxed upper bound.
    def visit(prefix):
        if prefix in leaves:
            return 1
        check(len(prefix) < len(ds), "uncovered residue assignment")
        check(any(l[:len(prefix)] == prefix for l in leaves), "missing branch")
        return sum(visit(prefix + (r,)) for r in range(ds[len(prefix)]))

    count = visit(())
    check(count == len(leaves), "redundant leaf")
    return f"y={y}: Z=z*={z}, {len(ps)-1} primes, excluded {t}, {count} leaves"


if __name__ == "__main__":
    groups = json.loads(Path(__file__).with_name("certificates.json").read_text(encoding="utf-8"))
    check([(g["y"], g["z"], g["t"]) for g in groups] ==
          [(23, 157, 163), (31, 211, 223), (59, 701, 709)], "wrong cases")
    for group in groups:
        print(verify(group))
