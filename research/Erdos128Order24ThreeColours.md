# Erdős 128, three-colourable graphs near the 24-vertex edge floor

Let \(G\) be a triangle-free, three-colourable graph on 24 vertices with independence number at most eight. If \(e(G)\le78\), then a twelve-vertex set spans at most eleven edges.

The three colour classes each have eight vertices. In a hypothetical counterexample any pair of colour classes has at least 24 edges between them. Otherwise take one entire class and the four vertices of the other class with smallest crossing degrees. Their total is at most half the number of edges between the classes, hence at most eleven. More generally the four lowest crossing degrees on either side of any pair of classes must sum to at least twelve. If the total number of edges across that pair is at most 27, every crossing degree is at least three. In fact, if the fourth-lowest degree were at least four, the four highest degrees would contribute at least sixteen, giving at least 28 edges. Thus the four lowest degrees are all at most three and must sum to exactly twelve.

Write \(e(A,B)=24+r\), taking \(A,B\) with the smallest pairwise excess \(r\); write \(s,t\) for the other two excesses, with \(C\) the unused colour class. Then \(r+s+t\le6\) and \(r\le2\). Since \(e(A,B)\le26\), each vertex of \(A\cup B\) has at least three neighbors across that pair. Give such a vertex a surplus equal to its degree across that pair minus three. For \(u\in C\), write \(t_u\) for the sum of the surpluses at the neighbors of \(u\).

If \(r\le1\), a vertex \(u\) of \(C\) with degree \(d\le5\) has \(16-d\) nonneighbors in \(A\cup B\), spanning at most \(25-3d\) edges because its deleted neighborhood is independent. A uniformly chosen eleven-set among these nonneighbors has expected edge count at most
\[
(25-3d)\frac{11\cdot10}{(16-d)(15-d)}<12.
\]
Adding \(u\) would give a sparse half. If \(r=2\), the excesses are all two, so again each vertex of \(C\) has degree at least six, this time because both its crossing degrees are at least three.

For a degree-six vertex \(u\in C\), let \(W\) be its ten nonneighbors in \(A\cup B\). Its six removed neighbors are independent, and deleting them removes exactly \(18+t_u\) distinct edges from \(G[A\cup B]\). Hence \(e(W)=6+r-t_u\). If \(v\ne u\) belongs to \(C\) and \(c(u,v)\) denotes their codegree, then \(W\cup\{u,v\}\) has at most \(6+r-t_u+d(v)-c(u,v)\) edges. In particular for two degree-six vertices, the construction works whenever \(c(u,v)+t_u\ge r+1\).

## The pair with 24 or 25 edges

When \(r=0\), the degrees of \(C\) sum to at most 54. If at least three are six, some pair shares a neighbor, since there are only sixteen vertices in \(A\cup B\). If there are exactly two of degree six, all six others have degree seven. If the two degree-six neighborhoods meet we are done. Otherwise a degree-seven vertex has at least two neighbors in at least one of the two disjoint neighborhoods of size six, as only four vertices lie outside their union. This degree-six and degree-seven pair gives at most six edges in \(W\) and at most five after adding the pair.

When \(r=1\), there are at least three degree-six vertices in \(C\) since its degrees sum to at most 53. Choose three. If any two have codegree at least two we are done. Otherwise at least two pairs have codegree one, since a single shared neighbor among three six-sets could reduce the union size only from eighteen to seventeen. Thus each of the three participates in some pair with codegree one. If any has positive \(t_u\), that pair gives a sparse half. Otherwise all three neighborhoods avoid the two vertices of positive surplus in \(A\cup B\). Their union has at most fourteen vertices, so the sum of their pairwise intersections is at least four, contradicting the bound of one per pair.

## The pair with 26 edges

When \(r=2\), there is an edge \(ab\) between vertices of positive surplus in \(A,B\). To prove this, suppose the surplus vertices on both sides form an independent set. Each side has total surplus two and hence either one or two such vertices. If there are four in all, deleting them removes sixteen edges, leaving ten on twelve vertices. If there are three, include a fourth vertex from the side with two surplus vertices. The deleted set contains at most one edge, so at least fifteen edges are removed. If there are two, each has degree five across the pair. Include two more vertices on the side of \(a\) that miss \(b\). There are three nonneighbors of \(b\) on that side including \(a\), so this is possible and again deletes sixteen edges. All cases give a sparse half, proving the existence of \(ab\).

Both \(a,b\) have at least three neighbors in \(C\), and these neighborhoods are disjoint by triangle-freeness. Since at least four vertices in \(C\) have degree six, at least two degree-six vertices see \(a\) or \(b\) and have positive \(t_u\). Choose four degree-six vertices including two with positive \(t_u\). Their six pairwise codegrees sum to at least eight: their 24 incidences are spread over sixteen vertices, and a vertex with \(d\) incidences contributes \(\binom d2\ge d-1\). On the other hand, without a sparse half every pair meeting the two marked vertices has codegree at most one and the remaining pair has codegree at most two. This yields a total of at most seven, a contradiction.
