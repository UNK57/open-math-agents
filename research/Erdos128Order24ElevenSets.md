# Erdős 128, structure around an eleven-set

Assume a triangle-free graph on 24 vertices has at least 12 edges on every set of size 12. Let (A) have size 11 and write (e=e(G[A])). For any (v
otin A), completing (A) with (v) shows that (d_A(v)ge 12-e). If (ele6), all thirteen outside vertices have at least six neighbors in (A). Two adjacent outside vertices have disjoint neighborhoods in (A), so those thirteen vertices would be independent. This contradicts the dense-half hypothesis. Thus (ege7).

Suppose now that (e=7). The graph on (V\setminus A) is bipartite. To see this, choose a shortest odd cycle if one exists, with length (2k+1). Each cycle vertex sees at least five vertices of (A). Each vertex of (A) sees at most (k) cycle vertices by triangle-freeness. Double counting gives (5(2k+1)le11k), hence (kge5). The complement has size 13. A shortest odd cycle of length 13 is chordless, since a chord splits it into a shorter odd cycle and an even one. Any twelve consecutive vertices of the chordless 13-cycle span just eleven edges.

It remains to exclude an 11-cycle, with labels (c_i) for (i) modulo 11. Equality in the incidence count forces each cycle vertex to have exactly five neighbors in (A), and each vertex of (A) to have exactly five neighbors on the cycle. Every independent five-set of the cycle is of the form (P_i=\{c_i,c_{i+2},c_{i+4},c_{i+6},c_{i+8}\}). If (t_i) counts the vertices of (A) having pattern (P_i), the difference between the crossing totals in columns (i) and (i-2) is (t_i-t_{i+1}). The column totals are constant and the row multiplicities sum to eleven, so every (t_i=1). Write (a_i) for the corresponding vertex of (A).

An edge between (a_i) and (a_j) is possible only when the two patterns are disjoint, which happens precisely for (j=i\pm1). The cycle is chordless. Pick the cycle indices (0,2,3,5,7,9) and the (A) indices (0,2,4,6,8,10). The resulting twelve vertices span one cycle edge, nine crossing edges and at most one edge in (A). Thus they span at most eleven edges, again a contradiction.

The counting inequalities and incidence equality are in `Erdos128CrossingDegrees.lean`. The finite checks for the five-set patterns, disjointness and the explicit witness are in `Erdos128Order24Cycle11.lean`. The graph interpretation of the masks and the shortest-cycle argument are given above.

This also gives a way to branch when a ten-set spans exactly two edges. Among its fourteen outside vertices some vertex has at most five crossing neighbors, as otherwise the fourteen are independent. Adding that vertex produces an eleven-set with at most seven edges, which must have exactly seven, and its complement is bipartite by the argument above.
