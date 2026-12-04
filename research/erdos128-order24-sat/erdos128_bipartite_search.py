"""Incremental SAT search in the order-24 independent-nine-set cases.

The three high-degree color classes are independent. If present, the last
vertex has at most three neighbors in the distinguished nine-set. We may
complete every allowed edge other than a low-to-nine-set edge whenever it
creates no triangle. An UNSAT result here is computational evidence until
the encoding and proof are independently certified.
"""

import argparse
import gzip
import itertools
import json
import random
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).with_name("math-deps")))

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver


N = 24
HALF = 12
EDGE_LIMIT = 11
FULL = (1 << N) - 1


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def make_mask(group):
    return sum(1 << v for v in group)


def edge_count(adjacency, mask):
    return sum((adjacency[v] & mask).bit_count() for v in vertices(mask)) // 2


def find_independent(adjacency, candidates=FULL, need=10):
    if need == 0:
        return 0
    if candidates.bit_count() < need:
        return None
    v = max(vertices(candidates), key=lambda i: (adjacency[i] & candidates).bit_count())
    rest = candidates ^ (1 << v)
    found = find_independent(adjacency, rest & ~adjacency[v], need - 1)
    if found is not None:
        return found | (1 << v)
    return find_independent(adjacency, rest, need)


def almost_independent_ten(adjacency):
    found = find_independent(adjacency)
    if found is not None:
        return found
    for u in range(N):
        for v in vertices(adjacency[u] & ~((1 << (u + 1)) - 1)):
            endpoints = (1 << u) | (1 << v)
            common_nonneighbors = FULL & ~(adjacency[u] | adjacency[v] | endpoints)
            rest = find_independent(adjacency, common_nonneighbors, 8)
            if rest is not None:
                return endpoints | rest
    return None


def improve_half(adjacency, mask):
    while True:
        inside = list(vertices(mask))
        outside = list(vertices(FULL ^ mask))
        degree = [(neighbors & mask).bit_count() for neighbors in adjacency]
        best_delta = 0
        best = mask
        for u in inside:
            for v in outside:
                delta = degree[v] - ((adjacency[u] >> v) & 1) - degree[u]
                if delta < best_delta:
                    best_delta = delta
                    best = mask ^ (1 << u) ^ (1 << v)
        if best == mask:
            return mask
        mask = best


def nearby_sparse_masks(adjacency, mask, limit):
    degree = [(neighbors & mask).bit_count() for neighbors in adjacency]
    current = sum(degree[u] for u in vertices(mask)) // 2
    for u in vertices(mask):
        for v in vertices(FULL ^ mask):
            moved = current - degree[u] + degree[v] - ((adjacency[u] >> v) & 1)
            if moved <= limit:
                yield mask ^ (1 << u) ^ (1 << v)


def exact_sparse_half(adjacency):
    order = sorted(range(N), key=lambda v: adjacency[v].bit_count())

    def search(remaining, need, chosen, edges):
        if edges > EDGE_LIMIT:
            return None
        if need == 0:
            return chosen
        if len(remaining) < need:
            return None
        additions = [(adjacency[v] & chosen).bit_count() for v in remaining]
        if edges + sum(sorted(additions)[:need]) > EDGE_LIMIT:
            return None
        for index, v in enumerate(remaining[: len(remaining) - need + 1]):
            found = search(
                remaining[index + 1 :], need - 1, chosen | (1 << v), edges + additions[index]
            )
            if found is not None:
                return found
        return None

    return search(order, HALF, 0, 0)


class SparseHalfSearch:
    def __init__(self, larger, has_low, solver_name, cut_path, completion, certify=False, export=False):
        self.seed = random.Random(120128 + 61 * larger + has_low)
        self.has_low = has_low
        self.groups = [
            tuple(range(9)),
            tuple(range(9, 9 + larger)),
            tuple(range(9 + larger, N - has_low)),
        ]
        if has_low:
            self.groups.append((N - 1,))
        self.pool = IDPool()
        self.solver = Solver(name=solver_name, with_proof=certify)
        self.clauses = [] if certify or export else None
        self.cut_path = cut_path
        self.completion = completion
        self.existing = set()
        self.model_count = 0
        self.edge_vars = {}

        for left, right in itertools.combinations(self.groups, 2):
            for u, v in itertools.product(left, right):
                self.edge_vars[u, v] = self.pool.id(("edge", u, v))
        self.encode_base()
        if cut_path.exists():
            for line in cut_path.read_text(encoding="utf-8").splitlines():
                if line.strip():
                    kind, mask = json.loads(line)
                    self.add_cut(kind, mask, save=False)

    def var(self, u, v):
        return self.edge_vars.get((min(u, v), max(u, v)))

    def within(self, mask):
        return [
            self.edge_vars[u, v]
            for u, v in itertools.combinations(vertices(mask), 2)
            if (u, v) in self.edge_vars
        ]

    def add_clause(self, clause):
        if self.clauses is not None:
            self.clauses.append(clause)
        self.solver.add_clause(clause)

    def cardinality(self, kind, literals, bound, escape=None):
        encode = CardEnc.atleast if kind == "minimum" else CardEnc.atmost
        if kind == "minimum" and len(literals) < bound:
            self.add_clause([] if escape is None else [escape])
            return
        clauses = encode(
            lits=literals, bound=bound, vpool=self.pool, encoding=EncType.seqcounter
        ).clauses
        for clause in clauses:
            self.add_clause(clause if escape is None else clause + [escape])

    def lex_descending(self, first, second):
        prefix = None
        for a, b in zip(first, second, strict=True):
            previous = [] if prefix is None else [-prefix]
            self.add_clause(previous + [a, -b])
            equal = self.pool.id()
            if prefix is not None:
                self.add_clause([-equal, prefix])
            self.add_clause([-equal, -a, b])
            self.add_clause([-equal, a, -b])
            self.add_clause(previous + [-a, -b, equal])
            self.add_clause(previous + [a, b, equal])
            prefix = equal

    def require_matching(self, left, right, bound):
        matching = {}
        for u, v in itertools.product(left, right):
            mark = self.pool.id()
            matching[u, v] = mark
            self.add_clause([-mark, self.var(u, v)])
        for u in left:
            self.cardinality("maximum", [matching[u, v] for v in right], 1)
        for v in right:
            self.cardinality("maximum", [matching[u, v] for u in left], 1)
        self.cardinality("minimum", list(matching.values()), bound)

    def encode_base(self):
        independent, large, small = self.groups[:3]
        outside = tuple(v for group in self.groups[1:] for v in group)
        for v in outside:
            crossing = [self.var(v, i) for i in independent]
            if self.has_low and v == N - 1:
                self.cardinality("maximum", crossing, 3)
            else:
                self.cardinality("minimum", crossing, 4)
        for v in range(N):
            incident = [e for (a, b), e in self.edge_vars.items() if v in (a, b)]
            self.cardinality("maximum", incident, 9)

        for left, right in itertools.combinations(self.groups[:3], 2):
            # By König's theorem a smaller matching would give an independent
            # set of at least ten in the induced bipartite graph.
            self.require_matching(left, right, len(left) + len(right) - 9)

        for side, opposite in ((large, small), (small, large)):
            isolated = []
            for v in side:
                # Six neighbors in I force no neighbor in the opposite side.
                crossing = [self.var(v, i) for i in independent]
                high = self.pool.id()
                self.cardinality("maximum", crossing, 5, escape=high)
                isolated.append(high)
            self.cardinality("maximum", isolated, 9 - len(opposite))

        for x, y, z in itertools.combinations(range(N), 3):
            e1, e2, e3 = self.var(x, y), self.var(x, z), self.var(y, z)
            if e1 and e2 and e3:
                self.add_clause([-e1, -e2, -e3])

        # A missing allowed edge is maximal only when it has a common neighbor.
        for (u, v), e in self.edge_vars.items():
            if self.has_low and u in independent and v == N - 1:
                continue
            if self.completion == "outside" and (u in independent or v in independent):
                continue
            if self.completion == "none":
                continue
            blockers = []
            for w in range(N):
                if w == u or w == v:
                    continue
                a, b = self.var(u, w), self.var(v, w)
                if not a or not b:
                    continue
                both = self.pool.id()
                self.add_clause([-both, a])
                self.add_clause([-both, b])
                self.add_clause([both, -a, -b])
                blockers.append(both)
            self.add_clause([e, *blockers])

        # A lexicographically maximal crossing matrix satisfies both orders.
        for group in (large, small):
            for a, b in itertools.pairwise(group):
                self.lex_descending(
                    [self.var(a, v) for v in independent],
                    [self.var(b, v) for v in independent],
                )
        for a, b in itertools.pairwise(independent):
            self.lex_descending(
                [self.var(a, v) for v in outside], [self.var(b, v) for v in outside]
            )

        # Lean's two-low exclusion also applies to the other fixed nine-set.
        for group in (large, small):
            if len(group) != 9:
                continue
            lows = []
            for outside_v in set(range(N)).difference(group):
                crossing = [self.var(outside_v, i) for i in group]
                low = self.pool.id()
                self.cardinality("minimum", crossing, 4, escape=low)
                lows.append(low)
            self.cardinality("maximum", lows, 1)

        for group, other in itertools.permutations(self.groups[:3], 2):
            need = HALF - len(group)
            if need > len(other):
                continue
            for additions in itertools.combinations(other, need):
                self.add_cut("dense", make_mask((*group, *additions)), save=False)

    def add_cut(self, kind, mask, save=True):
        pair = (kind, mask)
        if pair in self.existing:
            return False
        self.existing.add(pair)
        lits = self.within(mask)
        if kind == "alpha":
            assert mask.bit_count() == 10
            self.add_clause(lits)
        elif kind == "ten":
            # A 10-set with at most one edge gives a sparse half. If every
            # outside pair increases the edge total to at least 12, the
            # vertices with at most five crossing neighbors form a clique.
            # At least 12 other vertices have six crossing neighbors and
            # are therefore independent.
            assert mask.bit_count() == 10
            self.cardinality("minimum", lits, 2)
        elif kind == "dense":
            assert mask.bit_count() == HALF
            self.cardinality("minimum", lits, EDGE_LIMIT + 1)
        else:
            raise ValueError(f"Unknown cut {kind}")
        if save:
            with self.cut_path.open("a", encoding="utf-8") as handle:
                handle.write(json.dumps(pair) + "\n")
        return True

    def adjacency(self):
        model = {lit for lit in self.solver.get_model() if lit > 0}
        result = [0] * N
        for (u, v), e in self.edge_vars.items():
            if e in model:
                result[u] |= 1 << v
                result[v] |= 1 << u
        return result

    def step(self):
        self.solver.conf_budget(30000)
        solved = self.solver.solve_limited()
        if solved is None:
            return "budget"
        if solved is False:
            return "unsat"
        self.model_count += 1
        adjacency = self.adjacency()
        indep = almost_independent_ten(adjacency)
        if indep is not None:
            assert self.add_cut("ten", indep)
            candidates = list(nearby_sparse_masks(adjacency, indep, 1))
            self.seed.shuffle(candidates)
            for candidate in candidates[:36]:
                self.add_cut("ten", candidate)
        cuts = 0
        sparse_candidates = set()
        for _ in range(32):
            chosen = make_mask(self.seed.sample(range(N), HALF))
            chosen = improve_half(adjacency, chosen)
            if edge_count(adjacency, chosen) <= EDGE_LIMIT:
                sparse_candidates.add(chosen)
                nearby = list(nearby_sparse_masks(adjacency, chosen, EDGE_LIMIT))
                self.seed.shuffle(nearby)
                sparse_candidates.update(nearby[:5])
        selected = sorted(sparse_candidates)
        self.seed.shuffle(selected)
        for candidate in selected[:40]:
            cuts += self.add_cut("dense", candidate)
        if indep is not None or cuts:
            return "cut"
        chosen = exact_sparse_half(adjacency)
        if chosen is not None:
            assert self.add_cut("dense", chosen)
            return "exact cut"
        self.cut_path.with_suffix(".candidate.json").write_text(
            json.dumps(adjacency) + "\n", encoding="utf-8"
        )
        return "candidate"

    def export_cnf(self):
        cnf_path = self.cut_path.with_suffix(".cnf")
        with cnf_path.open("w", encoding="ascii", newline="\n") as handle:
            handle.write(f"p cnf {self.pool.top} {len(self.clauses)}\n")
            for clause in self.clauses:
                handle.write(" ".join(map(str, clause)) + " 0\n")
        print(f"Recorded {len(self.clauses)} clauses in {cnf_path.name}.", flush=True)

    def certify(self, seconds):
        self.export_cnf()
        proof_path = self.cut_path.with_suffix(".drat.gz")
        start = time.monotonic()
        deadline = start + seconds
        while time.monotonic() < deadline:
            self.solver.conf_budget(30000)
            result = self.solver.solve_limited()
            if result is None:
                continue
            if result is False:
                proof = self.solver.get_proof()
                if proof is not None:
                    with gzip.open(proof_path, "wt", encoding="ascii", newline="\n") as handle:
                        for line in proof:
                            handle.write(line + "\n")
                    print(f"UNSAT in {time.monotonic()-start:.1f}s, {len(proof)} proof lines.", flush=True)
                    return
                print("UNSAT, but the selected solver did not return a proof.", flush=True)
                return
            print("The fixed formula is satisfiable.", flush=True)
            return
        print("The fixed formula reached the time budget.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large", type=int, choices=(7, 8, 9), required=True)
    parser.add_argument("--low", type=int, choices=(0, 1), required=True)
    parser.add_argument("--seconds", type=float, default=30)
    parser.add_argument("--solver", default="g4")
    parser.add_argument("--completion", choices=("all", "outside", "none"), default="all")
    parser.add_argument("--certify", action="store_true")
    parser.add_argument("--export", action="store_true")
    args = parser.parse_args()
    if args.large < 15 - args.low - args.large:
        parser.error("The selected high-degree class must be a larger side.")

    path = Path(__file__).with_name(f"erdos128-sat-{args.large}-{args.low}.jsonl")
    search = SparseHalfSearch(
        args.large, args.low, args.solver, path, args.completion,
        certify=args.certify, export=args.export
    )
    if args.certify:
        search.certify(args.seconds)
        search.solver.delete()
        return
    if args.export:
        search.export_cnf()
        search.solver.delete()
        return
    start = time.monotonic()
    deadline = start + args.seconds
    next_report = start + 10
    result = "not started"
    while time.monotonic() < deadline:
        result = search.step()
        now = time.monotonic()
        if result in ("unsat", "candidate"):
            break
        if now >= next_report:
            print(
                f"{now-start:.0f}s {result}, {search.model_count} models, "
                f"{len(search.existing)} cuts",
                flush=True,
            )
            next_report = now + 10
    print(
        f"case {args.large}/{15-args.low-args.large}, low={args.low}: {result}; "
        f"{search.model_count} models, {len(search.existing)} cuts, "
        f"{time.monotonic()-start:.1f} seconds",
        flush=True,
    )
    search.solver.delete()


if __name__ == "__main__":
    main()
