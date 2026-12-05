"""Rebuild the CNFs, traces and measurements using only Python's standard library."""

import copy
import json
from fractions import Fraction
from itertools import combinations, product
from math import gcd
from pathlib import Path

from check_trace import replay
from compiler import Direct, Proof, Tables, refute
from integer_dual import obstruction


HERE = Path(__file__).resolve().parent
OUT = HERE/"examples"


def save_json(path, data):
    path.write_text(json.dumps(data, ensure_ascii=True, separators=(",", ":"))+"\n")


def save_case(name, ins, trace, **details):
    cnf, proof = OUT/(name+".cnf"), OUT/(name+".trace.json")
    ins.write(cnf)
    save_json(proof, trace)
    metrics = replay(cnf, json.loads(proof.read_text()))
    return dict(case=name, cnf_bits=len(ins.bit), clauses=len(ins.clauses),
                trace_bytes=proof.stat().st_size, **metrics, **details)


def cycle(n):
    return Direct([2]*n, [((v, (v+1) % n), [(0, 1), (1, 0)]) for v in range(n)])


def linear_odd_cycle(ins):
    """Work directly with singleton bits, with no products or auxiliary bits."""
    p = Proof(1)
    clauses = {frozenset(s): i for s, i in ins.forbidden}
    n = len(ins.domains)
    kills = []
    for root in range(2):
        path = []
        a = root
        for u in range(n):
            v = (u+1) % n
            bad = clauses[frozenset([(u, a), (v, a)])]
            path.append(p.add(p.line("input", bad), p.line("input", ins.total[v])))
            a = 1-a
        assert a != root
        upper = p.line("input", ins.exclusive[0, 0, 1])
        kills.append(p.line("divide", p.add(*path, upper), 2))
    return p.final_trace(p.add(*kills, p.line("input", ins.total[0])))


def tseitin(edges, charged):
    n = 1+max(v for e in edges for v in e)
    rows = []
    for v in range(n):
        scope = tuple(i for i, edge in enumerate(edges) if v in edge)
        charge = int(v in charged)
        rows.append((scope, [t for t in product(range(2), repeat=len(scope)) if sum(t) % 2 == charge]))
    return Direct([2]*len(edges), rows)


def quadratic_xor(ins):
    """Select an inconsistent subset by GF(2) elimination and derive its sum in CP(2)."""
    basis, witness = {}, None
    for i, (scope, allowed) in enumerate(ins.constraints):
        assert len(scope) == 3 and len(set(scope)) == 3
        charge = sum(next(iter(allowed))) % 2
        mask = sum(1 << v for v in scope)
        tag = 1 << i
        while mask:
            v = mask.bit_length()-1
            if v not in basis:
                basis[v] = (mask, charge, tag)
                break
            m, c, t = basis[v]
            mask, charge, tag = mask ^ m, charge ^ c, tag ^ t
        if not mask and charge:
            witness = tag
            break
    assert witness is not None
    p = Proof(2)
    clause = dict(ins.forbidden)
    positive, negative = [], []
    for i, (scope, allowed) in enumerate(ins.constraints):
        if not (witness >> i) & 1:
            continue
        u, v, w = scope
        x = ins.bit[u, 1]
        h = sum(next(iter(allowed))) % 2
        inputs = []
        for a, b, c in [(0, 0, 1), (0, 1, 0), (1, 0, 0), (1, 1, 1)]:
            key = tuple(sorted(((u, a), (v, b), (w, c ^ h))))
            # Replace each (1 - x_{i,0}) by x_{i,1} using the lower simplex bound.
            inputs.append(p.add(p.line("input", clause[key]),
                                *(p.line("input", ins.total[j]) for j, val in key if val == 0)))
        A, B, C, D = inputs
        sq = p.line("times_x", p.line("lo", x), x)
        invsq = p.line("times_one_minus_x", p.line("hi", x), x)
        correction = p.line("scale", p.line("divide", p.add(sq, invsq), 2), 2)
        positive.append(p.add(p.line("times_one_minus_x", A, x), p.line("times_x", D, x), correction))
        negative.append(p.add(p.line("times_one_minus_x", B, x), p.line("times_x", C, x), correction))

    def balanced(ids):
        while len(ids) > 1:
            ids = [p.add(*ids[j:j+2]) for j in range(0, len(ids), 2)]
        return ids[0]

    return p.final_trace(p.add(p.line("divide", balanced(positive), 2),
                               p.line("divide", balanced(negative), 2)))


def selector():
    perm = (1, 0, 3, 4, 2)
    eq = list(enumerate(range(5)))
    ins = Direct([2, 5, 5, 5],
                 [((1, 2), eq), ((2, 3), eq), ((3, 1), list(enumerate(perm))),
                  ((0, 1), [(int(a >= 2), a) for a in range(5)])])
    return ins, perm


def selector_point(tables, perm, a, b):
    # Per-state mass on the two orbits. The selected total mass is (2a,3b).
    def mass(key):
        if not key:
            return 2*a + 3*b
        if len(key) == 1:
            (i, x), = key
            if i == 0:
                return (2*a, 3*b)[x]
            return a if x < 2 else b
        (i, x), (j, y) = key
        if i == 0:
            return (a if y < 2 else b) if x == int(y >= 2) else 0
        if (i, j) == (1, 3):
            return (a if x < 2 else b) if x == perm[y] else 0
        return (a if x < 2 else b) if x == y else 0
    return [mass(key) for key in tables.keys]


def satisfies(equations, point):
    return all(sum(v*point[i] for i, v in row.items()) == b for row, b in equations)


def sparse_torsion(h):
    """Two doubling chains impose 2**h * u = 2**(h-1); all entries are 0,+1,-1."""
    equations = [({1: 1}, 1)]
    next_var = 2

    def chain(start, count):
        nonlocal next_var
        for _ in range(count):
            copy_var, out = next_var, next_var+1
            next_var += 2
            equations.append(({copy_var: 1, start: -1}, 0))
            equations.append(({out: 1, start: -1, copy_var: -1}, 0))
            start = out
        return start

    left, right = chain(0, h), chain(1, h-1)
    equations.append(({left: 1, right: -1}, 0))
    return equations, next_var


def check_small_systems():
    checked = 0
    for a, b, c, d, s, t in product(range(-2, 3), repeat=6):
        det = a*d-c*b
        if det:
            feasible = (s*d-b*t) % det == 0 and (a*t-s*c) % det == 0
        elif a or b or c or d:
            i, j, h = (a, b, s) if a or b else (c, d, t)
            feasible = a*t == c*s and b*t == d*s and h % gcd(i, j) == 0
        else:
            feasible = (s, t) == (0, 0)
        rows = [({i: val for i, val in enumerate(pair) if val}, rhs)
                for pair, rhs in [((a, b), s), ((c, d), t)]]
        assert (obstruction(rows) is None) == feasible
        checked += 1
    return checked


def facets_and_controls():
    controls = {}
    square = cycle(4)
    t = Tables(square, 2)
    assert t.search() is None and len(square.solutions()) == 2
    controls["even_cycle"] = {"solutions": 2, "lazy_pin_search": "accept"}
    edges = list(combinations(range(4), 2))
    satisfiable = tseitin(edges, {0, 1})
    t = Tables(satisfiable, 3)
    solutions = satisfiable.solutions()
    for s in solutions:
        point = [int(all(s[v] == a for v, a in key)) for key in t.keys]
        assert satisfies(t.base, point)
        assert all(satisfies(t.pin(i), point) for i, z in enumerate(point) if z)
    controls["even_charge_K4"] = {"solutions": len(solutions), "all_solution_Dirac_rows_checked": True}
    odd = tseitin(edges, {0})
    t = Tables(odd, 2)
    assert t.search() is None
    controls["odd_charge_K4_width_2"] = {"solutions": len(odd.solutions()), "lazy_pin_search": "accept"}
    t = Tables(odd, 3)
    legal_in_block = {tuple(k): sum(j not in t.removed for j in ids) for k, ids in t.blocks.items()}
    uniform = [Fraction(0) if j in t.removed else Fraction(1, legal_in_block[tuple(v for v, _ in key)])
               for j, key in enumerate(t.keys)]
    assert satisfies(t.base, uniform) and all(z >= 0 for z in uniform)
    controls["odd_charge_K4_lift"] = {"normalized_nonnegative_rational_point": True,
                                      "native_lift_CG_rank": 1}
    ins, perm = selector()
    t = Tables(ins, 2)
    for name, a, b, anchor in [("unrestricted", -1, 1, None),
                                ("tag_0", Fraction(1, 2), 0, 0),
                                ("tag_1", 0, Fraction(1, 3), 1)]:
        point = selector_point(t, perm, a, b)
        assert satisfies(t.base, point)
        if anchor is not None:
            j = t.ids[((0, anchor),)]
            assert satisfies(t.pin(j), point) and min(point) >= 0
            d, _ = t.query(j)
        else:
            d = None
            assert min(point) < 0 and t.query(0) is None
        controls["selector_"+name] = dict(orbit_state_weights=[str(a), str(b)], obstruction_modulus=d)
    point = selector_point(t, perm, -1, 1)
    j = t.ids[((1, 2),)]
    assert point[j] == 1 and satisfies(t.base, point) and not satisfies(t.pin(j), point) and t.query(j)
    controls["single_coefficient_vs_Dirac"] = {"one_coordinate_is_1_in_an_integer_point": True,
                                               "whole_block_pin_infeasible": True}
    d, _ = obstruction([({0: 4}, 2)])
    assert d == 4 and all((4*0-2) % p == 0 or any((4*x-2) % p == 0 for x in range(p))
                          for p in (2, 3, 5, 7))
    controls["prime_power_arithmetic"] = {"equation": "4z=2", "obstruction_modulus": d}
    controls["sparse_lattice_stress"] = []
    for height in (4, 8, 16, 32, 64):
        rows, n = sparse_torsion(height)
        d, mult = obstruction(rows)
        assert d == 2**height
        controls["sparse_lattice_stress"].append(dict(height=height, columns=n, rows=len(rows), modulus=str(d),
                                                      modulus_bits=d.bit_length(),
                                                      max_multiplier_bits=max(mult.values()).bit_length()))
    controls["integer_systems_agreeing_with_2_by_2_determinant_test"] = check_small_systems()
    assert refute(Direct([], [((), [()])]), 1) is None and refute(Direct([0], []), 1)
    controls["empty_domain_and_true_nullary"] = "passed"
    return controls


def main():
    OUT.mkdir(exist_ok=True)
    cases = []
    for n in (3, 9):
        ins = cycle(n)
        cases.append(save_case(f"odd-cycle-{n}-CP", ins, linear_odd_cycle(ins), solutions=len(ins.solutions())))
    edges = list(combinations(range(4), 2))
    ins = tseitin(edges, {0})
    t = Tables(ins, 3)
    cases.append(save_case("K4-coh", ins, t.search(), cuts=t.events, solutions=len(ins.solutions())))
    cases.append(save_case("K4-quadratic", ins, quadratic_xor(ins), solutions=len(ins.solutions())))
    size = 16
    edges = [(v, (v+1) % size) for v in range(size)]
    edges += [(u+size, v+size) for u, v in edges]+[(v, v+size) for v in range(size)]
    ins = tseitin(edges, {0})
    cases.append(save_case("prism32-quadratic", ins, quadratic_xor(ins), vertices=32,
                           edges=len(edges), total_charge=1))
    ins, _ = selector()
    t = Tables(ins, 2)
    preferred = [t.ids[((0, 0),)]]
    trace = t.search(preferred)
    cases.append(save_case("selector-2-3", ins, trace, cuts=t.events, solutions=len(ins.solutions())))
    # A falsely repeated argument collapses its scope to a single variable.
    ins = Direct([2], [((0, 0), [(0, 1), (1, 0)])])
    t = Tables(ins, 1)
    cases.append(save_case("repeated-argument", ins, t.search(), cuts=t.events, solutions=len(ins.solutions())))
    # A disabled nullary relation is exactly an empty input clause.
    ins = Direct([], [((), [])])
    cases.append(save_case("false-nullary", ins, refute(ins, 1), solutions=len(ins.solutions())))
    controls = facets_and_controls()
    for rule, bad in [("divide", lambda op: [op[0], op[1], 1000003]),
                      ("input", lambda op: [op[0], -1]),
                      ("add", lambda op: [op[0], 10**8, op[2]])]:
        trial = copy.deepcopy(trace)
        idx = next(i for i, op in enumerate(trial["steps"]) if op[0] == rule)
        trial["steps"][idx] = bad(trial["steps"][idx])
        try:
            replay(OUT/"selector-2-3.cnf", trial)
        except ValueError:
            controls["tamper_"+rule] = "rejected"
        else:
            raise RuntimeError("a damaged proof passed")
    trial = dict(trace, degree_limit=1)
    try:
        replay(OUT/"selector-2-3.cnf", trial)
    except ValueError:
        controls["degree_cap_tamper"] = "rejected"
    else:
        raise RuntimeError("a degree-two proof passed as linear CP")
    (HERE/"results.json").write_text(json.dumps(dict(cases=cases, controls=controls), indent=2)+"\n")
    for case in cases:
        print(case["case"], case["lines"], case["actual_degree"], case["coefficient_bits"],
              case["final_division_rank"])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run with Python assertions enabled")
    main()
