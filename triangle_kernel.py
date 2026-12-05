"""Translate the saved triangular DIMACS trace into a standalone Lean replay."""
from collections import Counter
import json
from pathlib import Path
from check_trace import read_cnf, replay

root = Path(__file__).resolve().parent
def main():
    cnf = root/"examples/homogeneous-triangle.cnf"
    trace = json.loads((root/"examples/homogeneous-triangle.trace.json").read_text())
    replay(cnf, trace)
    n, clauses = read_cnf(cnf)
    rows, costs = [], [0]
    def add(a,b):
        return {m:a.get(m,0)+b.get(m,0) for m in a.keys()|b.keys()}
    def lean(p):
        def mono(m):
            return " * ".join(f"x {v-1}" for v in m) if m else "1"
        terms = [f"(({z}:ℤ) : CohProof.Poly V) * ({mono(m)})" for m,z in sorted(p.items()) if z]
        return " + ".join(terms) or "0"
    inputs = []
    for clause in clauses:
        p = Counter({():-1})
        for v in clause:
            p[(abs(v),)] += 1 if v>0 else -1
            p[()] += int(v<0)
        inputs.append(dict(p))
    for v in range(1,n+1):
        inputs.extend([{(v,):1},{():1,(v,):-1}])
    source = ["import Trace","noncomputable section","open CohProof MvPolynomial",
              "namespace CohProof.TriangleReplay",f"abbrev V := Fin {n}","private def x (i : V) : Poly V := X i",
              "private theorem linearTerm (c : ℤ) (p : Poly V) (h : p.totalDegree ≤ 1) : "
              "((c : Poly V)*p).totalDegree ≤ 1 := by\n  apply (totalDegree_mul _ _).trans\n  "
              "rw [show (c:Poly V) = C c by simp, totalDegree_C, zero_add]; exact h",
              "def trianglePremises : List (Poly V) := [\n  "+",\n  ".join(lean(p) for p in inputs)+"]",
              "private abbrev F := trianglePremises", "private def t0 : Tape V := []",
              "private theorem ok0 : Checked 2 F t0 0 := .nil"]
    for j,(op,*args) in enumerate(trace["steps"]):
        cost = 1
        if op in ("input","lo","hi"):
            i = args[0] if op=="input" else len(clauses)+2*(args[0]-1)+int(op=="hi")
            p=inputs[i]
            code=f".input {i}"; rule="exact .input (by rfl)"
        elif op=="zero":
            p={}; code=".zero"; rule="exact .zero"
        elif op=="add":
            a,b=args
            p=add(rows[a],rows[b]); code=f".add {j-1-a} {j-1-b}"
            rule=(f"have h : p{j} = p{a} + p{b} := by unfold p{j} p{a}"+
                  (f" p{b}" if b!=a else "")+"; ring\n  rw [h]\n  exact .add rfl rfl")
        elif op=="scale":
            a,d=args; p={m:d*z for m,z in rows[a].items()}; code=f".scale {j-1-a} {d}"
            cost=d.bit_length()+1
            rule=f"have h : p{j} = ({d}:Poly V)*p{a} := by unfold p{j} p{a}; ring\n  rw [h]\n  exact .scale {d} rfl"
        elif op=="divide":
            a,d=args; p={m:z//d for m,z in rows[a].items()}; r=rows[a].get((),0)%d
            code=f".divide {j-1-a} {d} {r}"; cost=2*(d.bit_length()+1)
            rule=(f"apply Valid.divide {d} {r} (by decide)\n  "
                  f"rw [show lineAt t{j} {j-1-a} = some p{a} from rfl]\n  congr 1\n  "
                  f"unfold p{a} p{j}\n  ring")
        elif op=="times_x":
            a,v=args; p={tuple(sorted((*m,v))):z for m,z in rows[a].items()}
            code=f".literal {j-1-a} ({v-1} : V)"
            rule=(f"have h : p{j} = p{a}*X ({v-1}:V) := by unfold p{j} p{a} x; ring\n  "
                  f"rw [h]\n  apply Valid.literal _ (p := p{a}) rfl\n  "
                  f"apply (totalDegree_mul _ _).trans\n  rw [totalDegree_X]\n  "
                  f"have hh : p{a}.totalDegree ≤ 1 := by\n    unfold p{a} x\n    "
                  "repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)\n    "
                  "all_goals apply linearTerm <;> simp\n  omega")
        else:
            raise ValueError(op)
        p={m:z for m,z in p.items() if z}
        rows.append(p);costs.append(costs[-1]+cost)
        source.extend([f"private def p{j} : Poly V := {lean(p)}",
                       f"private def t{j+1} : Tape V := ({code},p{j})::t{j}",
                       f"private theorem ok{j+1} : Checked 2 F t{j+1} {costs[-1]} := by\n  "
                       f"apply Checked.push ok{j}\n  {rule}"])
    count=len(rows)
    source.extend([f"def triangleTape : Tape V := t{count}",
                   f"theorem replay : Checked 2 trianglePremises triangleTape {costs[-1]} ∧ "
                   f"triangleTape.length = {count} ∧ lineAt triangleTape 0 = some (-1) := by\n  "
                   f"refine ⟨ok{count},rfl,?_⟩\n  change lineAt t{count} 0 = _\n  "
                   f"rw [show lineAt t{count} 0 = some p{count-1} from rfl]\n  congr 1\n  unfold p{count-1}\n  ring",
                   "#print axioms replay", "end CohProof.TriangleReplay"])
    (root/"TriangleReplay.lean").write_text("\n".join(source)+"\n")
if __name__ == "__main__":
    main()
