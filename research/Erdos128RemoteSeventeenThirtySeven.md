# Erdős 128, the nonneighborhood bound of 37 edges

Let \(H\) be a triangle-free graph on seventeen vertices, of maximum degree at most seven, with at least three, seven and twelve edges on every set of size nine, ten and eleven, respectively. Then \(e(H)\ge37\). This bound does not require an independence hypothesis or a graph enumeration.

The separate sixteen-vertex bound of 31 applies after every one-vertex deletion. Deletion averaging gives \(e(H)\ge\lceil17\cdot31/15\rceil=36\). Suppose \(e(H)=36\). Each vertex has degree at most five because deleting it leaves at least 31 edges.

Let \(P\) consist of the degree-five vertices. Put \(\delta(v)=(4-d(v))_+\) and \(D=\sum_v\delta(v)\). The degree sum gives \(|P|=D+4\). A degree-four vertex is called tight if its neighbors have total degree 18. Deletion of its independent neighborhood leaves a thirteen-vertex graph with at least 18 edges, so this neighbor sum is at most 18. At a degree-five vertex, the corresponding bound is 21 because the remainder on twelve vertices has at least fifteen edges.

Suppose there is no tight degree-four vertex. For a vertex \(v\) of degree four or five, the sum of its neighbors' degrees is then at most \(4d(v)+1\). Using \(d(u)=4+\mathbf{1}_{u\in P}-\delta(u)\) gives
\[
|N(v)\cap P|\le1+\sum_{u\in N(v)}\delta(u).
\]
For a vertex with degree at most three, the left side is at most three and \(\delta(v)\ge1\). Thus at every vertex the left side is at most \(1+\sum_{u\in N(v)}\delta(u)+2\delta(v)\). Summing counts every member of \(P\) five times and weights each \(\delta(u)\) by \(d(u)\le3\) whenever it is positive. Consequently \(5|P|\le17+5D\), contradicting \(|P|=D+4\).

Take a tight degree-four vertex \(v\). The graph \(K=H-N(v)\) has thirteen vertices and 18 edges, with \(v\) isolated. In \(K\), deleting any pair of distinct vertices removes at most six edges because the remaining eleven vertices span at least twelve. If a vertex of \(K\) had degree five, every other vertex would have degree at most two, giving total degree at most 29. If a vertex had degree four, no second vertex could have degree four and any degree-three vertex would have to be its neighbor, giving total degree at most 32. Both contradict total degree 36. Therefore every vertex of \(K\) other than \(v\) has degree exactly three. They induce a cubic graph \(C\) on twelve vertices, with 18 edges.

The four neighbors of \(v\) in \(H\) have degrees summing to 18. Since their degrees are at most five, one such neighbor \(p\) has degree five. Its four neighbors other than \(v\) lie in \(C\) by triangle-freeness. They are independent. Delete three of them from \(C\), leaving nine vertices and exactly nine edges. With \(v\) and \(p\) added, the resulting eleven-set has nine edges from \(C\), the edge \(vp\), and one edge from \(p\) to the fourth neighbor. This contradicts the eleven-set lower bound.

The theorem `remote_seventeen_edge_count_from_densities` in Erdos128Order24Deletion.lean verifies this argument, including the sixteen-vertex bound, from the triangle, degree and induced-density hypotheses. It uses only the standard axioms of Lean and Mathlib.

## Consequences at order 24

Assume a maximal triangle-free counterexample on 24 vertices has independence number at most eight. Each proper nonneighbor graph of a vertex has maximum degree at most seven and the same bounds on nine-, ten- and eleven-sets. The nonneighbor lower bounds for orders fifteen through nineteen are now \(26,31,37,42,47\). The first two were proved separately, and the last two follow from the seventeen-vertex result by deletion averaging.

For degrees four through eight, the costs \(d^2+L(23-d)\) are \(63,67,73,80,90\). Each is at least \(7d+31\). Summing over the 24 vertices yields \(24m\ge14m+744\), so \(m\ge75\). The maximum-degree-six case is excluded since such a graph has at most 72 edges. If \(m=75\), the degree counts satisfy \(4n_4+n_5+3n_8\le6\). The theorem `order24_edge_count` in the same file verifies the graph argument from maximality, the degree bounds and the induced-density assumptions in the full graph.
