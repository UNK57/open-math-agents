# Erdős 128, an 84-edge floor at order 26

Suppose a triangle-free graph on 26 vertices has at least fourteen edges on every thirteen-set. Pass to a maximal triangle-free supergraph on the same vertices, preserving the density condition. This graph has at least 84 edges. At exactly 84 edges its maximum degree is seven or eight, and at most two vertices have degree eight.

## Small-set bounds

There is no independent eleven-set \(I\). Otherwise at most one outside vertex can have at most six neighbors in \(I\), since two such vertices would complete it with at most thirteen edges. The at least fourteen outside vertices with seven or more neighbors in \(I\) would be independent by triangle-freeness. It follows that the maximum degree is at most ten.

Every twelve-set has at least eight edges. Otherwise each of the fourteen outside vertices needs at least seven neighbors in it, which again makes the outside independent. Every eleven-set has at least four edges. If it had at most three, the outside vertices with at most five crossing neighbors would have to be pairwise adjacent, since any nonadjacent such pair would complete it with at most thirteen edges. At most two are in that clique, so at least thirteen outside vertices have at least six crossing neighbors and are independent.

For any vertex of degree \(d\), its proper nonneighbors induce a graph \(H\) on \(25-d\) vertices. Every ten-, eleven- and twelve-set of \(H\) has respectively at least four, eight and fourteen edges by adding the root. The maximum degree in \(H\) is at most nine, since every nonneighbor sees at least one member of the root neighborhood by maximality.

## Bounds for the nonneighbor graphs

For graphs with these conditions, write \(L(q)\) for a lower bound at order \(q\). Single-vertex averaging gives \(L(12)=14,L(13)=17,L(14)=20\). Each edge survives in \(q-2\) of the \(q\) one-vertex deletions.

At order fifteen the averaging bound is 24. If there are exactly 24 edges, each vertex has degree at most four, since deleting it leaves at least 20 edges. There are at least three degree-four vertices by the degree sum. Any three such vertices must induce at least two edges, since deleting an independent or one-edge triple would leave at most thirteen edges on twelve vertices. Thus every such triple induces a path of length two, and there are at most four degree-four vertices. Five of them would have ten triples with two edges each, although each edge is counted three times. If there are three degree-four vertices, the other twelve degrees are all three. If there are four, there are ten degree-three vertices and one degree-two vertex. Choose a nonadjacent pair of degree-four vertices and one degree-three vertex missing both. This is possible since the two degree-four neighborhoods cover at most eight vertices. Deleting the independent triple removes eleven edges and leaves thirteen. Thus \(L(15)=25\) is valid.

At order sixteen averaging now gives at least 29 edges. If there are exactly 29, each degree is at most four. By degree sum at least ten vertices have degree four. They contain an independent four-set, which removes sixteen edges, again leaving thirteen on twelve vertices. The elementary Ramsey fact needed here is that a triangle-free graph on nine vertices has an independent four-set. A degree of at least four gives one directly. A degree of at most two gives a vertex plus an independent triple in at least six nonneighbors, and the remaining cubic case is impossible by parity. In the six-vertex fact, look at any vertex and use either three of its neighbors or two nonadjacent vertices among at least three nonneighbors. We obtain \(L(16)=30\).

Averaging gives \(L(17),L(18),L(19)\ge34,39,44\). Deleting the independent neighborhood of a vertex of degree \(d\) deletes exactly the sum of its neighbors' degrees. On a \(q\)-vertex graph, summing over vertices gives
\[
q m\ge\sum_v\bigl(d(v)^2+L(q-d(v))\bigr).
\]
For \(q=20\), averaging first gives 49. The costs for degrees zero through nine are bounded below by
\[
(49,45,43,43,46,50,56,66,78,89),
\]
each at least \(4d+30\). Thus \(20m\ge8m+600\) and \(L(20)=50\) is valid. For \(q=21\), averaging first gives 56. The costs are bounded below by
\[
(56,51,48,48,50,55,61,69,81,95),
\]
each at least \(6d+25\). Thus \(21m\ge12m+525\), and we may use \(L(21)=59\). Averaging propagates this to orders 22–25 as \(65,72,79,86\).

## Edge and degree constraints on the 26-vertex graph

The neighbor-deletion costs for degrees zero through ten are now bounded below by
\[
(86,80,76,74,75,75,80,88,98,111,125).
\]
Each is at least \(8d+32\), so \(26m\ge16m+832\) and \(m\ge84\). At \(m=84\) the total slack above this line is at most eight. Every vertex degree lies between five and nine. Writing \(n_i\) for the degree counts, we have
\[
3n_5 + 2n_8 + 7n_9 \le 8.
\]

If \(n_9>0\), there is exactly one degree-nine vertex \(r\), no degree-five or degree-eight vertices, nine degree-seven vertices, and sixteen degree-six vertices. The degree-nine root has neighbor degree sum at most \(84-30=54\), so its nine neighbors are all degree six. Each of these neighbors has neighbor degree sum at most \(84-44=40\). Its edge to \(r\) uses three units of excess above the all-six baseline of 36, so it has at most one degree-seven neighbor. The nine neighbors of \(r\) are independent. Besides \(r\) and the nine degree-seven vertices, their only possible neighbors are the seven degree-six vertices nonadjacent to \(r\). At least 36 edges run from the nine to these seven.

Each degree-seven vertex has at most three neighbors of degree seven, since its neighbor degree sum is at most \(84-39=45\), and none is adjacent to \(r\). Therefore the nine degree-seven vertices send at least 36 edges to the degree-six class. At most nine of these go to the neighbors of \(r\), and at most six go to the other seven degree-six vertices, whose degree sum of 42 is already used by the at least 36 edges from the neighbors of \(r\). This is a contradiction. At 84 edges the maximum degree is therefore seven or eight.

## At most two degree-eight vertices at 84 edges

Suppose there are at least three degree-eight vertices. The slack budget precludes degree five, so all degrees are six, seven or eight. There are either three degree-eight vertices and six degree-seven vertices, or four of each. In the first case the total slack in the individual neighborhood-deletion inequalities is at most two, and in the second it is zero.

At a degree-eight vertex the neighbor degree sum is at most \(50\). Call it tight if the sum equals 50. Its proper nonneighbors then induce a graph with 34 edges on seventeen vertices. Since each one-vertex deletion there leaves at least 30 edges on sixteen vertices, it is 4-regular. Thus a proper nonneighbor of a tight degree-eight vertex has codegree equal to its degree minus four. The neighbor-degree bound at a degree-seven vertex is 45, so it has at most one degree-eight neighbor. The corresponding bound at degree six is 40, so it has at most two degree-eight neighbors.

If the degree-eight vertices are independent, pick a tight one. This exists because at least three such vertices share a slack budget of at most two. It has exactly two degree-seven neighbors and six degree-six neighbors. Its codegree with each of two other degree-eight vertices is four. These common neighbors have degree six, and the two common-neighbor sets are disjoint because no degree-six vertex sees three degree-eight vertices. They cannot fit into six neighbors.

Now let \(p,q\) be adjacent degree-eight vertices. Each has only degree-six neighbors besides the other and is tight, since the base cost of eight degree-six neighbors is 48. Any third degree-eight vertex \(s\) is nonadjacent to both. The four common neighbors with \(p\) and the four with \(q\) have degree six and are disjoint by triangle-freeness at \(pq\). So all eight neighbors of \(s\) have degree six, using two units of slack. This immediately contradicts the zero slack budget when there are four degree-eight vertices.

With three degree-eight vertices, all degree-seven vertices must now be tight and miss the entire degree-eight class. Each therefore has three degree-seven and four degree-six neighbors. A tight degree-seven vertex has 39 edges in its proper nonneighbors, a graph of order eighteen. Every one-vertex deletion from that graph leaves at least 34 edges, so its maximum degree is at most five. In particular its two vertices \(p,q\) have lost at least three neighbors each and hence each shares at least three neighbors with the root. These two sets are disjoint and consist of degree-six vertices, since each of \(p,q\) has only the other as a neighbor outside degree six. This exceeds the four degree-six neighbors of the root.
