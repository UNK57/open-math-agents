# Erdős 128 at order 26, at least 87 edges

Let \(G\) be an edge-maximal triangle-free graph on 26 vertices in which every 13-set induces at least fourteen edges. Then \(G\) has at least 87 edges. We use the [previous local bounds](Erdos128Order26EdgeBound.md), the [exclusion of a degree-nine vertex below 93 edges](Erdos128Order26IndependentNine.md), and the [exclusion of a degree-eight vertex through 86 edges](Erdos128Order26DegreeEight.md). The accompanying Lean file checks the numerical implications used below.

## Eighteen proper nonneighbors need forty edges

Consider a triangle-free graph \(H\) on eighteen vertices in which each twelve-set has at least fourteen edges. The earlier bounds for orders fourteen through eighteen are \(20,25,30,34,39\), and their proofs use only the twelve-set condition. Suppose \(H\) has exactly 39 edges. Deleting any one vertex leaves at least 34 edges, so its maximum degree is at most five.

For a vertex of degree four, delete its independent neighborhood. The remaining graph on fourteen vertices, including the isolated root, has at least twenty edges. If it has exactly twenty, its thirteen vertices other than the root form a graph \(K\) with twenty edges, maximum degree at most five, and at least fourteen edges in every eleven-set. Deleting any two vertices of \(K\) removes at most six edges. A degree-five vertex forces all other degrees to be at most two, giving degree sum at most 29. A degree-four vertex forces every other degree to be at most three, and every degree-three vertex to be its neighbor, giving degree sum at most 32. If all degrees are at most three, their sum is at most 39. In every case the sum must be 40. Thus the neighborhood degree sum at a degree-four vertex of \(H\) is at most \(39-21=18\).

For a vertex of degree three, delete its neighborhood. The remaining graph has at least 25 edges. If it has exactly 25 edges, its fourteen vertices other than the isolated root form a graph \(K\) with 25 edges, maximum degree at most five, and at least fourteen edges in each eleven-set. Deleting three vertices removes at most eleven edges. The vertices of degree at least four therefore contain no independent triple and number at most five, by the elementary Ramsey bound at order six. At least four are needed to reach degree sum 50. If there are four, all have degree five and the other ten have degree three. If there are five, at least three have degree five and at least seven of the other nine have degree three, since the total degree sum is within two of the upper bound 52. In either case choose two nonadjacent degree-five vertices. Every degree-three vertex would have to see both, since deleting the resulting triple removes at most eleven edges. This exceeds degree five. Thus the neighborhood degree sum at a degree-three vertex of \(H\) is at most \(39-26=13\).

The neighborhood degree sum at degree five is at most \(39-17=22\), since deletion retains thirteen vertices. The same operation at degrees zero through five gives bounds on the retained edge count that, after adding the square of the root degree, yield costs \((39,35,34,35,37,42)\). Their sum is at most \(18\cdot39\), by summing neighborhood degree sums over all vertices. Subtracting \(6d+12\) from each cost gives slack \((27,17,10,5,1,0)\) and a total slack budget of eighteen. If \(n_i\) counts vertices of degree \(i\), then \(n_0=0\). The degree sum gives \(n_5=6+n_3+2n_2+3n_1\) and \(n_4=12-2n_3-3n_2-4n_1\). The remaining budget is \(12+3n_3+7n_2+13n_1\le18\). In particular there are no vertices below degree three, and \(a=n_3\) lies between zero and two. The degree-five class \(P\) has \(6+a\) vertices.

Write \(h(v)\) and \(\ell(v)\) for the number of degree-five and degree-three neighbors of \(v\). The neighborhood degree-sum bounds say \(h(v)-\ell(v)\le2\) at degrees four and five and \(h(v)-\ell(v)\le1\) at degree three. Call a degree-five vertex \(p\) tight if it attains its bound. The twelve proper nonneighbors of a tight \(p\) have exactly seventeen edges, since removing the independent neighborhood deletes 22. Adjoining \(p\) to any eleven-set shows that each eleven-set there has at least fourteen edges. Their maximum induced degree is at most three. Hence each degree-five proper nonneighbor of \(p\) shares at least two neighbors with \(p\). There are \(3+a-\ell(p)\) such vertices. Counting these common neighbors through \(N(p)\) gives

\[
2(3+a-\ell(p))\le\sum_{u\in N(p)}(h(u)-1)
\le 5+\sum_{u\in N(p)}\ell(u)-\ell(p)
\le 5+3a-4\ell(p).
\]

The last inequality uses triangle-freeness: a degree-three neighbor of \(p\) has no edges inside \(N(p)\), and each of the other degree-three vertices has at most three. Consequently \(1+2\ell(p)\le a\), and any tight vertex has no degree-three neighbor.

The sum of the pointwise slacks in the bounds on \(h(v)-\ell(v)\) is \(6-3a\), using \(\sum h(v)=5(6+a)\) and \(\sum\ell(v)=3a\). If \(a=0\), deleting all six members of \(P\) leaves a twelve-set with \(39-30+e(P)\) edges, so \(e(P)\ge5\). Some vertex of \(P\) has two neighbors in \(P\) and is tight, contradicting \(1\le a\). If \(a=2\), every vertex attains its bound, so a degree-three vertex has at least one degree-five neighbor, and that neighbor is tight. If \(a=1\), at least four members of \(P\) are tight. Each must attain equality in the common-neighbor bound above and therefore contains all three neighbors of the unique degree-three vertex in its own neighborhood. Each of those three neighbors would have at least four degree-five neighbors, although the pointwise bounds allow at most three when there is only one degree-three vertex. This rules out 39 edges.

## Applying the new bound at order 26

Averaging now gives a lower bound of 45 edges at order nineteen. The bounds 50 and 59 at orders twenty and twenty-one remain valid. The costs for deleting an independent neighborhood in \(G\) are therefore at least

\[
(86,80,76,74,75,75,81,89,98,111,125)
\]

at degrees zero through ten. Each is at least \(8d+33\), so \(26m\ge16m+858\) for \(m=e(G)\), and \(m\ge86\).

Suppose \(m=86\). The prior degree-eight and degree-nine exclusions, and the independence bound ruling out degree ten, give \(\Delta(G)\le7\). The slack above \(8d+33\) is at most two in total. There are no vertices below degree five and at most one degree-five vertex. Such a vertex would exhaust all slack, requiring neighborhood degree sum \(86-50=36\), although each of its five neighbors has degree at most seven. Thus the degree classes are \(L\) of size ten at degree six and \(P\) of size sixteen at degree seven.

Each vertex of \(P\) has at least three neighbors in \(L\), since its neighborhood degree sum is at most \(86-40=46\). Each vertex of \(L\) has at least one neighbor in \(L\), since its neighborhood degree sum is at most \(86-45=41\). The cross-edge count is therefore between 48 and 50 and even, leaving either five or six edges in \(L\).

If \(L\) has five edges, it is a perfect matching. The total excess of the number of \(L\)-neighbors of members of \(P\) above three is two. Choose any \(r\in L\) and take four of its five neighbors in \(P\), discarding a neighbor with the largest excess. These four are independent and have total excess at most one. Together with \(L\setminus\{r\}\) they form a 13-set inducing at most \(4+4\cdot2+1=13\) edges. If \(L\) has six edges, each member of \(P\) has exactly three neighbors in \(L\). There are 48 cross edges, so there is an \(r\in L\) with at least four neighbors in \(P\). Use four of those neighbors together with \(L\setminus\{r\}\). The 13-set induces at most \(5+4\cdot2=13\) edges. Both outcomes contradict the required density.
