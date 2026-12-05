"""Replay syntactic, binary-coefficient CP(k) on an ordinary DIMACS input."""

import argparse
import json
from collections import Counter
from pathlib import Path


def read_cnf(path):
    clauses = []
    n = count = None
    for line in path.read_text().splitlines():
        words = line.split()
        if not words or words[0] == "c":
            continue
        if words[0] == "p":
            assert words[:2] == ["p", "cnf"] and n is None
            n, count = map(int, words[2:])
        else:
            vals = list(map(int, words))
            assert vals[-1] == 0 and all(1 <= abs(x) <= n for x in vals[:-1])
            clauses.append(vals[:-1])
    assert n is not None and count == len(clauses)
    return n, clauses


def replay(cnf_path, trace):
    if not __debug__:
        raise RuntimeError("run with Python assertions enabled")
    n, clauses = read_cnf(cnf_path)
    k = trace["degree_limit"]
    assert type(k) is int and k >= 1
    # A row is the polynomial P in P >= 0. The empty monomial is the constant.
    # Repeated variables are retained as powers. No Boolean reduction is implicit.
    rows, ranks = [], []
    counts = Counter()
    largest_coefficient = largest_parameter = degree = widest = 0

    def lincomb(p, a, q, b):
        out = {m: v*a for m, v in p.items()}
        for m, v in q.items():
            out[m] = out.get(m, 0) + b*v
        return {m: v for m, v in out.items() if v}

    def ref(i):
        assert type(i) is int and 0 <= i < len(rows), "invalid premise"
        return rows[i]

    def variable(i):
        assert type(i) is int and 1 <= i <= n

    for no, command in enumerate(trace["steps"]):
        op, *args = command
        counts[op] += 1
        rank = 0
        try:
            if op == "input":
                (i,) = args
                assert type(i) is int and 0 <= i < len(clauses)
                p = Counter({(): -1})
                for literal in clauses[i]:
                    p[(abs(literal),)] += 1 if literal > 0 else -1
                    p[()] += int(literal < 0)
            elif op in ("lo", "hi"):
                (i,) = args
                variable(i)
                p = {(i,): 1} if op == "lo" else {(): 1, (i,): -1}
            elif op == "add":
                i, j = args
                p = lincomb(ref(i), 1, ref(j), 1)
                rank = max(ranks[i], ranks[j])
            elif op == "scale":
                i, a = args
                assert type(a) is int and a > 0
                p = {m: a*v for m, v in ref(i).items()}
                largest_parameter = max(largest_parameter, a)
                rank = ranks[i]
            elif op == "divide":
                i, d = args
                assert type(d) is int and d > 0
                assert all(v % d == 0 for m, v in ref(i).items() if m), "inexact coefficient division"
                # Rounding the RHS upwards floors the constant term on the left.
                p = {m: v//d for m, v in ref(i).items()}
                largest_parameter = max(largest_parameter, d)
                rank = ranks[i] + 1
            elif op in ("times_x", "times_one_minus_x"):
                i, x = args
                variable(x)
                base = ref(i)
                assert all(len(m) < k for m in base), "multiplicand degree"
                xp = {tuple(sorted(m + (x,))): v for m, v in base.items()}
                p = xp if op == "times_x" else lincomb(base, 1, xp, -1)
                rank = ranks[i]
            else:
                raise AssertionError("unknown proof rule " + op)
            p = {m: v for m, v in p.items() if v}
            assert all(len(m) <= k for m in p), "degree limit"
        except (AssertionError, ValueError, TypeError, IndexError) as exc:
            raise ValueError(f"invalid step {no} {command}: {exc}") from exc
        rows.append(p)
        ranks.append(rank)
        largest_coefficient = max([largest_coefficient] + [abs(v) for v in p.values()])
        degree = max([degree] + [len(m) for m in p])
        widest = max(widest, sum(1 for m in p if m))
    if not rows or rows[-1] != {(): -1}:
        raise ValueError("last line must be exactly 0 >= 1")
    return dict(lines=len(rows), rules=dict(sorted(counts.items())), actual_degree=degree,
                maximum_abs_coefficient_or_constant=largest_coefficient,
                coefficient_bits=largest_coefficient.bit_length(), max_rule_parameter=largest_parameter,
                parameter_bits=largest_parameter.bit_length(), max_monomials_in_line=widest,
                final_division_rank=ranks[-1], maximum_division_rank=max(ranks))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf", type=Path)
    parser.add_argument("trace", type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("run with Python assertions enabled")
    print(json.dumps(replay(args.cnf, json.loads(args.trace.read_text())), indent=2))
