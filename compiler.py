"""Generate DAG CP(k) traces from explicit constraints and signed table obstructions."""

from itertools import combinations, product
from pathlib import Path

from integer_dual import obstruction


class Direct:
    """One-hot DIMACS. Repeated occurrences refer to the same input variable."""

    def __init__(self, domains, constraints):
        self.domains = tuple(domains)
        if any(type(q) is not int or q < 0 for q in self.domains):
            raise ValueError("domain sizes must be nonnegative integers")
        self.variables = tuple(range(len(self.domains)))
        self.bit = {}
        self.clauses, self.total, self.exclusive, self.forbidden = [], {}, {}, []
        for v, q in enumerate(self.domains):
            for a in range(q):
                self.bit[v, a] = len(self.bit)+1
            self.total[v] = self.clause([self.bit[v, a] for a in range(q)])
            for a, b in combinations(range(q), 2):
                self.exclusive[v, a, b] = self.clause([-self.bit[v, a], -self.bit[v, b]])
        self.constraints = [(tuple(occ), set(map(tuple, allowed))) for occ, allowed in constraints]
        for occurrences, allowed in self.constraints:
            scope = tuple(sorted(set(occurrences)))
            for t in self.assignments(scope):
                assignment = dict(zip(scope, t))
                if tuple(assignment[v] for v in occurrences) not in allowed:
                    literals = [-self.bit[v, a] for v, a in zip(scope, t)]
                    self.forbidden.append((tuple(zip(scope, t)), self.clause(literals)))

    def clause(self, literals):
        self.clauses.append(literals)
        return len(self.clauses)-1

    def assignments(self, scope):
        return product(*(range(self.domains[v]) for v in scope))

    def solutions(self):
        return [t for t in self.assignments(self.variables)
                if all(tuple(t[v] for v in occ) in allowed for occ, allowed in self.constraints)]

    def write(self, path):
        header = f"p cnf {len(self.bit)} {len(self.clauses)}\n"
        Path(path).write_text(header + "".join(" ".join(map(str, c+[0]))+"\n" for c in self.clauses))


class Proof:
    def __init__(self, k):
        self.k, self.steps, self.cache = k, [], {}

    def line(self, op, *args):
        zero = self.cache.get(("zero",))
        if zero is not None and args:
            if op == "add" and zero in args:
                return args[1] if args[0] == zero else args[0]
            if op in ("scale", "divide", "times_x", "times_one_minus_x") and args[0] == zero:
                return zero
        entry = (op,) + args
        if entry not in self.cache:
            self.cache[entry] = len(self.steps)
            self.steps.append(entry)
        return self.cache[entry]

    def weighted(self, terms):
        ids = [self.line("scale", i, w) if w != 1 else i for i, w in terms if w > 0]
        if not ids:
            return self.line("zero")
        current = ids[0]
        for i in ids[1:]:
            current = self.line("add", current, i)
        return current

    def add(self, *ids):
        return self.weighted((i, 1) for i in ids)

    def final_trace(self, last):
        # Keep only ancestors of the contradiction and give all lines fresh indices.
        unary = {"scale", "divide", "times_x", "times_one_minus_x"}
        needed, stack = set(), [last]
        while stack:
            i = stack.pop()
            if i in needed:
                continue
            needed.add(i)
            op, *args = self.steps[i]
            stack.extend(args[:2] if op == "add" else args[:1] if op in unary else [])
        renumber, steps = {}, []
        for i in sorted(needed):
            op, *args = self.steps[i]
            if op == "add":
                args = [renumber[j] for j in args]
            elif op in unary:
                args[0] = renumber[args[0]]
            renumber[i] = len(steps)
            steps.append([op]+args)
        return {"degree_limit": self.k, "steps": steps}


class Tables:
    def __init__(self, instance, k):
        self.instance, self.k, self.proof = instance, k, Proof(k)
        self.blocks, self.keys, self.ids, self.nonneg, self.simplex = {}, [], {}, {}, {}
        self.base, self.proofs, self.removed, self.events = [], [], {}, []
        p = self.proof
        self.zero = p.line("zero")
        for size in range(min(k, len(instance.domains))+1):
            for scope in combinations(instance.variables, size):
                self.blocks[scope] = []
                for tup in instance.assignments(scope):
                    key = tuple(zip(scope, tup))
                    index = len(self.keys)
                    self.keys.append(key)
                    self.ids[key] = index
                    self.blocks[scope].append(index)
        if not instance.bit:
            raise ValueError("handle empty domains and nullary-only inputs directly from their empty clause")
        self.nonneg[0] = p.add(p.line("lo", 1), p.line("hi", 1))
        self.simplex[()] = (self.zero, self.zero)
        self.row({0: 1}, 1, self.zero, self.zero)
        for v, q in enumerate(instance.domains):
            if q == 0:
                raise ValueError("empty-domain refutation is the input empty clause")
            alo = p.line("input", instance.total[v])
            x = instance.bit[v, 0]
            upper = p.line("hi", x)
            for a in range(1, q):
                pairwise = [p.line("input", instance.exclusive[v, b, a]) for b in range(a)]
                combined = p.weighted([(upper, a-1)]+[(i, 1) for i in pairwise])
                upper = combined if a == 1 else p.line("divide", combined, a)
            self.simplex[(v,)] = (alo, upper)
        for j, key in enumerate(self.keys[1:], 1):
            v, a = key[-1]
            x = instance.bit[v, a]
            self.nonneg[j] = (p.line("lo", x) if len(key) == 1 else
                              p.line("times_x", self.nonneg[self.ids[key[:-1]]], x))
        for scope, block in self.blocks.items():
            if not scope:
                continue
            for v in scope:
                parent = tuple(i for i in scope if i != v)
                pos, neg = self.simplex[(v,)]
                grouped = {i: [] for i in self.blocks[parent]}
                for child in block:
                    key = tuple(t for t in self.keys[child] if t[0] != v)
                    grouped[self.ids[key]].append(child)
                pos_rows, neg_rows = [], []
                for i, children in grouped.items():
                    up, down = neg, pos
                    for pair in self.keys[i]:
                        up = p.line("times_x", up, instance.bit[pair])
                        down = p.line("times_x", down, instance.bit[pair])
                    row = {j: -1 for j in children}
                    row[i] = 1
                    self.row(row, 0, up, down)
                    pos_rows.append(up)
                    neg_rows.append(down)
                if len(scope) >= 2 and scope not in self.simplex:
                    lo, hi = self.simplex[parent]
                    self.simplex[scope] = (p.add(lo, *neg_rows), p.add(hi, *pos_rows))
        for j, key in enumerate(self.keys):
            pairs = set(key)
            for forbidden, clause in instance.forbidden:
                if pairs.issuperset(forbidden):
                    if not forbidden:
                        raise ValueError("false nullary constraint has an immediate input refutation")
                    premises = [p.line("input", clause)]
                    for pair in forbidden:
                        premises.append(self.below(key, pair))
                    line = p.add(*premises)
                    if len(forbidden) > 1:
                        line = p.line("divide", line, len(forbidden))
                    self.kill(j, line)
                    break

    def below(self, key, pair):
        """Derive x_pair - m_key >= 0 by adding successive product bounds."""
        p = self.proof
        prior = (pair,)
        rows = []
        for q in key:
            if q != pair:
                rows.append(p.line("times_one_minus_x", self.nonneg[self.ids[prior]], self.instance.bit[q]))
                prior = tuple(sorted(prior+(q,)))
        return p.add(*rows)

    def row(self, terms, rhs, pos, neg):
        self.base.append((terms, rhs))
        self.proofs.append((pos, neg))

    def kill(self, j, line):
        self.removed[j] = line
        self.row({j: 1}, 0, self.nonneg[j], line)

    def pin(self, j):
        scope = tuple(v for v, _ in self.keys[j])
        return [({i: 1}, int(i == j)) for i in self.blocks[scope]]

    def query(self, j):
        return obstruction(self.base + self.pin(j))

    def cut(self, j, cert, commit=True):
        """Compile a pinned dual into two parallel CG cuts and remove its zero class."""
        p = self.proof
        d, w = cert
        scope = tuple(v for v, _ in self.keys[j])
        block = self.blocks[scope]
        weight = {i: w.get(len(self.base)+h, 0) for h, i in enumerate(block)}
        pivot = weight[j]
        residues = {i: (weight[i]-pivot) % d for i in block}
        left, right = [], []
        for h, (pos, neg) in enumerate(self.proofs):
            if h in w:
                left.append((pos, w[h]))
                right.append((neg, w[h]))
        pos, neg = self.simplex[scope]
        left.append((pos, pivot))
        right.append((neg, pivot))
        for i, r in residues.items():
            if r:
                left.append((self.nonneg[i], r))
                right.append((self.nonneg[i], d-r))
        lo = p.line("divide", p.weighted(left), d)
        hi = p.line("divide", p.weighted(right), d)
        cover = p.add(lo, hi)
        # The cover says that some positive-residue indicator is 1.
        extras = [self.nonneg[i] for i in block if i != j and residues[i] == 0]
        line = p.add(cover, neg, *extras)
        c = sum(w.get(h, 0)*b for h, (_, b) in enumerate(self.base))+pivot
        assert c % d != 0
        self.events.append(dict(tuple=list(self.keys[j]), modulus=d, rhs=c,
                                residue=c % d, positive_residue_cells=sum(r>0 for r in residues.values()),
                                dual_support=len(w)))
        if commit:
            self.kill(j, line)
        return line

    def search(self, preferred=()):
        # Lazy deletions are sound by monotonicity. One failing pin is enough to
        # make progress. A common postfixed family is preserved through every step.
        order = list(dict.fromkeys([0]+list(preferred)+list(range(1, len(self.keys)))))
        while True:
            for j in order:
                if j not in self.removed:
                    cert = self.query(j)
                    if cert:
                        line = self.cut(j, cert)
                        if j == 0:
                            return self.proof.final_trace(line)
                        break
            else:
                return None


def refute(instance, k, preferred=()):
    """Return a direct-CNF proof on rejection or None at a nonempty fixed point."""
    if type(k) is not int or k < 1:
        raise ValueError("the width must be a positive integer")
    if [] in instance.clauses:
        p = Proof(k)
        return p.final_trace(p.line("input", instance.clauses.index([])))
    if not instance.variables:
        return None
    return Tables(instance, k).search(preferred)
