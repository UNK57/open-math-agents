# Erdős 128, the seventeen-vertex case with an independent seven-set

Let \(H\) be a triangle-free graph on seventeen vertices, of maximum degree at most five. Suppose each ten-set has at least seven edges and each eleven-set has at least twelve. If \(H\) has an independent seven-set, then it cannot have exactly 36 edges.

Let \(I\) be an independent seven-set and \(B\) its complement. For \(v\in B\) write \(a_v=d_I(v)\) and \(b_v=d_B(v)\). Let \(x=\sum_{v\in B}a_v\), \(y=e(B)\), so \(x+y=36\). Every four-set \(Q\subset B\) gives an eleven-set \(I\cup Q\) and hence has \(\sum_{v\in Q}a_v+e(Q)\ge12\). The ten-set condition gives \(y\ge7\), so \(x\le29\).

Summing the four-set inequality over all 210 choices gives \(84x+28y\ge2520\) and therefore \(x\ge27\). Summing separately over all 84 four-sets through \(v\) gives
\[
8a_v+3b_v+4x+y\ge144 .
\]
Since \(a_v+b_v\le5\), this implies \(a_v\ge3\) if \(x=27\), and \(a_v\ge2\) in the two other cases. The first alternative contradicts \(x=27\) for ten vertices.

Call the vertices with \(a=2\) low and the vertices with \(a=3\) ordinary. Sum over the 28 four-sets through a pair \(u,v\), and write \(e_{uv}\in\{0,1\}\) for its adjacency indicator. A vertex outside the pair occurs seven times. An edge meeting the pair in one vertex occurs seven times and an edge disjoint from the pair occurs once. The result is
\[
21(a_u+a_v)+6(b_u+b_v)+15e_{uv}+7x+y\ge336 .
\]
For two low vertices the first two terms total at most \(21\cdot4+6\cdot6=120\). Since \(7x+y=6x+36\le210\), they must be adjacent. Triangle-freeness leaves at most two low vertices. In fact there is at least one, or else \(x\ge30\).

If there is just one low vertex, \(x\le29\) forces the other nine vertices to be ordinary. The low vertex has at most three neighbors in \(B\). Among its at least six ordinary nonneighbors there is an independent triple. To see the six-vertex assertion, fix a vertex in a triangle-free graph on six vertices. Three neighbors give an independent triple. Otherwise at least three other vertices miss it, and two of those are nonadjacent by triangle-freeness. The low vertex and the independent triple now give a four-set costing exactly \(2+3+3+3=11\).

If there are two low vertices, \(x\le29\) forces at least seven ordinary vertices. Each low vertex has at most three neighbors in \(B\), one of which is the other low vertex. At least three ordinary vertices therefore miss both low vertices. Any two of these ordinary vertices together with the low pair have crossing cost ten. The low pair contributes exactly one edge and there are no edges from the pair to the two ordinary vertices. The ordinary pair must be adjacent by the eleven-set condition. The three ordinary vertices are thus a triangle.

## Application to order 24

In the small-independence branch at order 24, every nonneighbor graph of a degree-six root has seventeen vertices and independence number at most seven. Its initial maximum degree bound is seven by maximality. When such a graph has only 36 edges, its maximum degree is at most five. Deleting any one vertex preserves the three induced densities and the maximum-degree-seven hypothesis, and the separate sixteen-vertex argument then gives at least 31 edges.

Thus a 36-edge nonneighborhood can only have independence number at most six. Erdos128RemoteSeventeenAlphaSeven.lean verifies the numerical parts of the independent-seven-set argument.
