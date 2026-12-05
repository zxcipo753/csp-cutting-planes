"""Replay the homogeneous three-division construction used by the Lean proof."""
from copy import deepcopy
from itertools import combinations
import json
from pathlib import Path
from check_trace import replay
from compiler import Direct, Tables
from experiments import cycle, selector, tseitin

HERE = Path(__file__).resolve().parent
class HomogeneousTables(Tables):
    def row(self, terms, rhs, pos, neg):
        if terms == {0: 1} and rhs == 1:
            return
        assert rhs == 0
        super().row(terms, rhs, pos, neg)

    def below(self, key, pair):
        p = self.proof
        prior = [pair]
        bounds = []
        for fact in key:
            if fact != pair:
                bound = p.line("hi", self.instance.bit[fact])
                for old in prior:
                    bound = p.line("times_x", bound, self.instance.bit[old])
                bounds.append(bound)
                prior.append(fact)
        return p.add(*bounds)

    def cut(self, j, cert, commit=True):
        p = self.proof
        d, w = cert
        scope = tuple(v for v, _ in self.keys[j])
        block = self.blocks[scope]
        mu = {a: w.get(len(self.base)+i, 0) for i, a in enumerate(block)}
        pivot = mu[j]
        assert 0 < pivot < d
        assert all(0 <= weight < d for weight in w.values())
        upper_simplex = self.simplex[scope][1]
        upper = p.add(upper_simplex, *(self.nonneg[a] for a in block if a != j))
        lo, hi = [], []
        for i, (pos, neg) in enumerate(self.proofs):
            if i in w:
                lo.append((pos, w[i]))
                hi.append((neg, w[i]))
        lo.append((upper, d-pivot))
        hi.extend([(upper_simplex, d), (upper, pivot)])
        for a in block:
            if a != j:
                lo.append((self.nonneg[a], mu[a]))
                hi.append((self.nonneg[a], d-mu[a]))
        first = p.line("divide", p.weighted(lo), d)
        second = p.line("divide", p.weighted(hi), d)
        final = p.line("divide", p.add(first, second), 2)
        self.events.append({"pin":self.keys[j], "modulus":d, "pivot":pivot, "dual_support":len(w)})
        if commit:
            self.kill(j, final)
        return final

def main():
    results = {}
    cases = [("triangle",cycle(3),2,()),("K4",tseitin(list(combinations(range(4),2)), {0}),3,()),
             ("selector",selector()[0],2,(((0,0),),))]
    for name, instance, width, order in cases:
        tables = HomogeneousTables(instance, width)
        trace = tables.search([tables.ids[key] for key in order])
        base = HERE/"examples"/("homogeneous-"+name)
        instance.write(base.with_suffix(".cnf"))
        path = base.with_suffix(".trace.json")
        path.write_text(json.dumps(trace,separators=(",",":"))+"\n")
        result = replay(base.with_suffix(".cnf"),json.loads(path.read_text()))
        assert "times_one_minus_x" not in result["rules"]
        result.update(cuts=tables.events,json_bytes=path.stat().st_size)
        results[name] = result
        print(name, result["lines"], result["actual_degree"], result["coefficient_bits"], flush=True)
    assert HomogeneousTables(cycle(4),2).search() is None
    damaged = deepcopy(trace)
    idx = next(i for i,s in enumerate(damaged["steps"]) if s[0] == "divide")
    damaged["steps"][idx][-1] = 1000003
    try:
        replay(base.with_suffix(".cnf"),damaged)
    except ValueError:
        pass
    else:
        raise AssertionError("altered divisor was accepted")
    (HERE/"homogeneous-results.json").write_text(json.dumps(
        {"cases":results,"controls":{"satisfiable_even_cycle":"accepted","altered_divisor":"rejected"}},
        indent=2)+"\n")

if __name__ == "__main__":
    main()
