# Erdős 128, improved edge bound at order 24

In the small-independence branch at order 24, take a maximal triangle-free graph with no sparse half and independence number at most eight. Every vertex has degree between four and eight. We prove that the graph has at least 72 edges and that equality requires 6-regularity. Any counterexample of maximum degree seven or eight therefore has at least 73 edges.

## The fifteen-vertex bound

Let \(H\) be a triangle-free graph on fifteen vertices, of maximum degree at most seven. Suppose every nine-set has at least three edges, every ten-set has at least seven, and every eleven-set has at least twelve. Deletion averaging gives lower bounds \(12,15,18,21,25\) for induced graphs on eleven through fifteen vertices. For example, each edge on \(q\) vertices survives in \(q-2\) of the \(q\) vertex deletions, so \(qL(q-1)\le(q-2)L_{\mathrm{actual}}(q)\).

Write \(m=e(H)\). Deleting the independent neighborhood of a vertex \(v\) of degree \(d\) removes exactly the sum of the degrees of its neighbors. The remaining graph on \(15-d\) vertices has at least \(25,21,18,15,12,7,3,0\) edges for \(d=0,\ldots,7\). Summing over the choice of \(v\) counts the degree of each neighbor once per incident edge. Thus
\[
15m\ge \sum_v f(d(v)),\qquad
f=(25,22,22,24,28,32,39,49).
\]
For all these degrees, \(f(d)\ge 4d+12\), whence \(7m\ge180\) and \(m\ge26\). At \(m=26\), the total excess over \(4d+12\) is at most two. The degrees lie between two and five and at most one vertex has degree two.

## Application to order 24

For any vertex \(v\) of the original graph, let \(H\) consist of its nonneighbors other than itself. Its order is \(23-d(v)\). Its maximum degree is at most seven because maximality gives each of its vertices a neighbor in \(N(v)\). Adding the isolated root to any nine-, ten-, or eleven-set in \(H\) implies the respective local conditions above, from the known ten-, eleven-, and twelve-set bounds in the full graph.

The fifteen-vertex argument and the separate sixteen- and seventeen-vertex arguments give lower bounds 26, 31 and 36. For induced graphs on eighteen and nineteen vertices satisfying the same hypotheses, deletion averaging propagates the seventeen-vertex bound to \(\lceil18\cdot36/16\rceil=41\) and then \(\lceil19\cdot41/17\rceil=46\). The maximum degree hypothesis passes to induced subgraphs.

Apply the independent-neighborhood count in the full graph, retaining the nonneighbors and the isolated root. For degrees four through eight, the costs \(d^2+L(23-d)\) are \(62,66,72,80,90\). Each is at least \(7d+30\), with equality only at six. Thus \(24m\ge14m+24\cdot30\), and equality implies 6-regularity. At \(m=73\), the slack also gives \(4n_4+n_5+n_7+4n_8\le10\), where \(n_d\) is the degree count.

Erdos128Order24Deletion.lean proves the fifteen-vertex edge bound from the respective induced-subgraph assumptions. It verifies the graph identities for deleting an independent set and summing the resulting bounds, the single-vertex averaging inequality, and the final integer budgets. The local bounds at orders sixteen and seventeen use the written graph arguments in the companion research notes.
