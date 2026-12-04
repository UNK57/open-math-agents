# Erdős 128, two order-24 cases with an independent nine-set

Fix an independent set (I) of size 9 in a hypothetical counterexample. Every set of size 12 has at least 12 edges. The crossing-degree argument allows at most one vertex (w) outside (I) with at most three neighbors in (I). The odd-cycle exclusion makes the graph on the other outside vertices bipartite, with parts (A,B). This computational supplement excludes ((|A|,|B|)=(9,6)) when (w) is absent and ((9,5)) when (w) is present.

## Why the Boolean formula is necessary

Only edges joining the displayed parts are variables. A hypothetical counterexample can be completed in this class by successively adding any available edge that keeps the graph triangle-free, holding all (wI) edges fixed. This preserves the lower bounds on induced edges and on high crossing degrees, and preserves the chosen partition and low vertex. At completion every missing eligible edge has a common neighbor. The encoding uses an auxiliary Boolean variable for each candidate pair of incident edges, with clauses equivalent to their conjunction.

The formula also enforces:

- The crossing-degree thresholds and all triangle exclusions. Every vertex neighborhood in a triangle-free graph is independent. A set of ten independent vertices would contradict the 12-set density through the ten-set lemma, so every vertex degree is at most 9.
- A matching of size at least (|P|+|Q|-9) between any two of (I,A,B). By König’s theorem, a smaller maximum matching would give a vertex cover whose complement has at least ten vertices and is independent.
- In either high part, a vertex with at least six neighbors in (I) has no neighbors in the opposite high part, since every vertex of that opposite part has at least four neighbors in (I). All such vertices together with the opposite part are independent, bounding their number.
- At most one low outside each explicitly identified independent nine-set, using the Lean crossing-degree theorem.
- All encoded size-12 sets have at least twelve edges. The recorded cuts with kind `ten` require at least two edges on the represented ten-set. The standalone crossing-degree Lean file proves exactly this necessary bound from triangle-freeness and 12-set density.
- Lexicographic orders on columns of the (I)-to-outside crossing matrix and on the rows within each high part. Relabel a counterexample to maximize the row-major bit string, ordering rows by (A,B,w) and allowing column permutations and within-part row permutations. An inverted pair of adjacent rows in one part or an inverted pair of adjacent columns would allow a swap increasing that string.

Every positive bound and every upper bound is expressed through the sequential counter from Python-SAT. The mask cuts may be generated from arbitrary failed models because each bound applies to every set of the stated size.

## Reproducing the certificate

The inputs are Python-SAT 1.9.dev25 and Lean 4.33.1 with the bundled CaDiCaL 2.1.2. The two JSONL files contain the cuts in their original order, and the SHA-256 file records the exact generated CNFs and LRAT proofs.

```sh
python erdos128_bipartite_search.py --large 9 --low 0 --export
python erdos128_bipartite_search.py --large 9 --low 1 --export
cadical --lrat --quiet -c 5000000 erdos128-sat-9-0.cnf erdos128-sat-9-0.lrat
cadical --lrat --quiet -c 5000000 erdos128-sat-9-1.cnf erdos128-sat-9-1.lrat
lean --run CheckGraphSAT.lean erdos128-sat-9-0.cnf erdos128-sat-9-0.lrat
lean --run CheckGraphSAT.lean erdos128-sat-9-1.cnf erdos128-sat-9-1.lrat
```

CaDiCaL uses exit code 20 for UNSAT. A regenerated valid proof may have a different hash. The Lean LRAT checker accepted 1,242,675 steps on the first input (342,192 clauses) and 1,209,022 steps on the second (153,122 clauses). The implication from the graph to the CNF is the argument above.
