# Erdős 128, three-colourable graphs near the 24-vertex edge floor

Let \(G\) be a triangle-free, three-colourable graph on 24 vertices with independence number at most eight. If \(e(G)\le77\), then a twelve-vertex set spans at most eleven edges.

The three colour classes each have eight vertices. In a hypothetical counterexample any pair of colour classes has at least 24 edges between them. Otherwise take one entire class and the four vertices of the other class with smallest crossing degrees. Their total is at most half the number of edges between the classes, hence at most eleven. More generally the four lowest crossing degrees on either side of any pair of classes must sum to at least twelve. If the total number of edges across that pair is at most 27, every crossing degree is at least three. In fact, if the fourth-lowest degree were at least four, the four highest degrees would contribute at least sixteen, giving at least 28 edges. Thus the four lowest degrees are all at most three and must sum to exactly twelve.

Write \(e(A,B)=24+r\), taking \(A,B\) with the smallest pairwise excess \(r\); write \(s,t\) for the other two excesses, with \(C\) the unused colour class. Since \(r+s+t\le5\), we have \(r=0\) or \(1\).

If \(r=0\), the graph between \(A\) and \(B\) is 3-regular. A vertex \(u\) of \(C\) with degree \(d\le5\) has \(16-d\) nonneighbors in \(A\cup B\), spanning \(24-3d\) edges because its deleted neighborhood is independent. A uniformly chosen eleven-set among these nonneighbors has expected edge count
\[
(24-3d)\frac{11\cdot10}{(16-d)(15-d)}\le11.
\]
Adding \(u\) would give a sparse half. Therefore all vertices of \(C\) have degree at least six. Their degree sum is \(48+s+t\le53\), so at least three have degree exactly six. Their neighborhoods of size six in \(A\cup B\) cannot be pairwise disjoint, since \(|A\cup B|=16\). Some degree-six pair has a common neighbor.

If \(r=1\), the other two excesses are at most three. All crossing degrees in all three pairs are thus at least three. At most \(s+t\le4\) vertices in \(C\) have degree greater than six. Fix four degree-six vertices. For each of the sixteen vertices \(x\in A\cup B\) let \(d_x\) count how many of the four have \(x\) as a neighbor. We have \(\sum_x d_x=24\), and the sum of their six pairwise codegrees is \(\sum_x\binom{d_x}{2}\ge\sum_x(d_x-1)=8\). Some degree-six pair therefore has codegree at least two.

Take such a pair \(u,v\in C\) of degree-six vertices with codegree at least \(r+1\). Let \(W\) be the ten vertices of \(A\cup B\) that are nonadjacent to \(u\). The six removed neighbors of \(u\) are independent. Each has at least three edges into the other of \(A,B\), so deleting them removes at least eighteen distinct edges from \(G[A\cup B]\). Hence \(e(W)\le6+r\). Adding \(u,v\) introduces at most \(6-(r+1)\) edges because \(u\) has no neighbors in \(W\) and \(C\) is independent. This gives the required twelve-set with at most eleven edges.

The case \(r=0\) extends through 78 edges. If there are exactly two degree-six vertices in \(C\), all six others must have degree seven since the degree sum is at most 54. If the two degree-six vertices have disjoint neighborhoods in \(A\cup B\), a degree-seven vertex must have at least two neighbors in at least one of those two neighborhoods. Using that degree-six vertex for \(u\) and the degree-seven vertex for \(v\) gives at most six edges in \(W\) and at most five more after adding the pair. If the degree-six neighborhoods meet, the preceding degree-six argument already applies.
