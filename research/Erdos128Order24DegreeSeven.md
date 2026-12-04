# Erdős 128, the sixteen-vertex nonneighborhood

Let \(H\) be a triangle-free graph on 16 vertices with maximum degree at most seven. Assume every nine-set has at least three edges, every ten-set has at least seven edges, and every eleven-set has at least twelve edges. Then \(H\) has at least 31 edges.

Let \(m=e(H)\). If \(v\) has degree \(d\), deleting its independent neighborhood removes exactly \(\sum_{u\in N(v)}d(u)\) edges. The remainder on \(16-d\) vertices has at least \(29,25,21,18,15,12,7,3\) edges, for \(d=0,\ldots,7\). The first six bounds follow by averaging deletions from the eleven-set hypothesis. The last two are the ten-set and nine-set hypotheses.

Summing over \(v\) gives \(16m\ge \sum_v f(d(v))\), where \(f(d)\) has values \(29,26,25,27,31,37,43,52\). Since \(f(d)\ge4d+15\), we have \(m\ge30\). At \(m=30\) equality forces all degrees to be three or four, with exactly four degree-three vertices and twelve degree-four vertices.

Take a degree-three vertex \(v\). Its three neighbors must all have degree four because deletion leaves at least 18 edges and therefore removes at most twelve edges. So \(H-N(v)\) has exactly 18 edges on thirteen vertices, one of them the isolated \(v\). Its maximum degree is at most three. Otherwise a vertex of degree four would force all degree-three vertices to be its neighbors and forbid any second vertex of degree four, since deleting any pair of vertices removes at most six edges. The degree sum would be at most \(4+4\cdot3+8\cdot2=32\), below 36. Consequently all twelve vertices other than \(v\) in \(H-N(v)\) have degree exactly three.

Any other degree-three vertex is nonadjacent to \(v\) and shares no neighbor with it. The four degree-three vertices therefore have disjoint neighborhoods of size three, partitioning the twelve degree-four vertices into four independent triples. Every degree-four vertex outside the triple of \(v\) loses exactly one neighbor when \(N(v)\) is deleted. This gives a perfect matching between each pair of triples.

Choose a vertex \(w\) in the first triple. Take its three neighbors in the other three triples together with the other two vertices of the first triple. The three neighbors are independent by triangle-freeness. Each misses the two selected vertices of the first triple because its edge into that triple belongs to a matching. This gives five independent degree-four vertices. Deleting them leaves an eleven-set with \(30-5\cdot4=10\) edges, a contradiction.

## Consequence at order 24

In the small-independence branch at order 24, take a maximal triangle-free counterexample. Its maximum degree is at most eight, and each nonneighbor of a fixed vertex has a neighbor in the deleted neighborhood by maximality. Thus the nonneighborhood has maximum degree at most seven. It satisfies the three density conditions above by adding the root. The nonneighborhood of a degree-seven vertex has at least 31 edges. Combined with the separate 36-edge bound for the nonneighborhood of a degree-six vertex, the local contributions \(d^2+L(23-d)\) for degrees four through eight are bounded below by \(59,63,72,80,89\), respectively.

For these five degrees \(2f(d)\ge17d+41\). Summing over vertices gives \(48m\ge34m+24\cdot41\). Thus every counterexample in the small-independence branch has at least 71 edges.
