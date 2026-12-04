Erdos 128, order 24. A fixed independent 9-set and an outside bipartition
of sizes 8 and 7, with every outside vertex having at least four neighbors
in the independent set.

Lean 4.33.1's LRAT checker accepted 2,963,683 steps for 639,454 clauses.
The graph-to-CNF reasoning is separate. The standard three-part encoding
is documented under research/erdos128-order24-sat in the author's fork.
Every added two_low clause uses the universal two-low exclusion
conditional on independence of its nine-set. Every eleven cut uses the
proved lower bound of seven edges on any eleven-set. Every ten cut uses
the earlier lower bound of two edges on any ten-set.
The three simple edge bounds (21 edges on any outside 15-set, 18 on any
outside 14-set and 81 in total) are credited to GP19991. Deletion averaging
gives the first two bounds. For the last, let x be the crossing edge total,
y the outside total, and choose one outside vertex with crossing degree a
and outside degree d. Summing the 91 twelve-sets formed by the nine-set and
a triple through this vertex gives 78a + 13x + y + 12d >= 1092.
Using y-d >= 18 gives 78a+13(x+y)>=1308. If x+y<=80, every outside
vertex has a>=4, hence x>=60 and y>=21, a contradiction.

Replay the certificate with
  lean --run CheckGraphSAT.lean erdos128-sat-8-0.cnf erdos128-8-0.lrat
Regenerate the formula with Python-SAT 1.9.dev25 by running
  python erdos128_bipartite_search.py --large 8 --low 0 --export
