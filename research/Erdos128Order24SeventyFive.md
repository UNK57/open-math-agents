# Erdős 128, the degree-seven structure at 75 edges

## A bound of 32 edges on sixteen vertices

Let \(H\) be triangle-free on sixteen vertices with maximum degree at most seven, with at least seven edges on every ten-set and twelve on every eleven-set. Then \(e(H)\ge32\).

The earlier bound is 31. Suppose equality holds. Each deletion leaves at least 26 edges by the fifteen-vertex bound, so the maximum degree is at most five. A vertex of degree three has a neighbor degree sum at most twelve. To see the improvement over the initial upper bound of thirteen, if the sum were thirteen, deleting its neighborhood would give thirteen vertices, eighteen edges and an isolated root. The other twelve vertices are cubic by the pair-deletion argument already used for the seventeen-vertex bound. The root has a neighbor of degree five since three degrees of at most four cannot sum to thirteen. Take three of that neighbor's four neighbors in the cubic graph and delete them. The nine remaining cubic vertices have nine edges. Adding the root and its degree-five neighbor gives an eleven-set of eleven edges, a contradiction.

Summing the independent-neighborhood deletion bounds now gives the costs
\[
f(0),\ldots,f(5)=31,27,25,28,31,37 .
\]
For degree zero the cost is the whole graph's edge count. The other terms use the respective orders 15, 14, 13, 12 and 11. The order-13 remainder has the improved bound of 19 just proved. Subtracting \(4d+15\) gives excesses \(16,8,2,1,0,2\), whose sum is at most eight. There can be no vertex of degree zero. A vertex of degree one would force all other degrees to be four, with total 61 instead of 62. Write \(D=n_3+2n_2\). The degree sum gives \(n_5=D-2\), and the excess budget gives \(D+2n_5\le8\), so \(2\le D\le4\).

The vertices of degree at least four induce a graph \(P\) with independence number at most four. Five independent such vertices would remove at least 20 edges, leaving an eleven-set with at most eleven. A triangle-free graph on nine vertices has an independent four-set: a vertex of degree at least four supplies one, a vertex of degree at most two can be added to an independent triple in its six or more nonneighbors, and the remaining possibility of cubicity violates parity. Here a triangle-free graph on six vertices has an independent triple by looking at a vertex and its neighbors or nonneighbors. Consequently a triangle-free graph on thirteen vertices with independence number at most four must be 4-regular. Its degree is at most four, and any smaller degree would give at least nine nonneighbors and hence an independent five-set. The same argument forbids such a graph on fourteen or more vertices.

It follows that \(|P|\le12\). Indeed, if \(|P|=13\), the three deleted low vertices have total degree at least eight, because \(D\le4\) permits at most one degree-two vertex among three lows. Their internal edge count is at most two, and \(P\) would have at most 25 edges rather than the required 26. Thus there are four low vertices, all of degree three. There are ten degree-four and two degree-five vertices.

Equality holds in the excess budget and in every individual neighborhood-deletion bound. Thus the neighbor degree sums at degrees three, four and five are 12, 16 and 19. Each degree-three or degree-four vertex has equally many neighbors of degree three and of degree five. Each degree-five vertex has one more neighbor of degree three than of degree five.

For any degree-three root \(a\), deleting its neighborhood leaves thirteen vertices with 19 edges and an isolated vertex. Every pair deletion there removes at most seven edges. A degree-five vertex would force all other degrees at most three, and every degree-three vertex to be its neighbor, giving degree sum at most \(5+5\cdot3+7\cdot2=34\). The maximum degree is thus at most four. Any two vertices of degree four must be adjacent, leaving at most two such vertices by triangle-freeness. Since the degree sum is 38 and the root is isolated, the other twelve vertices have degrees four, four and ten threes.

Any two nonadjacent degree-three vertices in \(H\) share no neighbor, since otherwise the second would fall below degree three in the first one's thirteen-vertex remainder. Adjacent pairs also have no common neighbor by triangle-freeness. Thus every vertex has at most one degree-three neighbor. In particular the two degree-five vertices \(p,q\) cannot be adjacent, because adjacency would give each two degree-three neighbors. Each then has exactly one degree-three neighbor. The four degree-three vertices have exactly one mutual edge \(ab\); its two endpoints must have different high neighbors, say \(p\) at \(a\) and \(q\) at \(b\). Their other two vertices have no high neighbor, by the local balance equation.

The degree-five vertices each see four degree-four vertices. Call the remaining neighbor of \(a\) vertex \(u\) and the remaining neighbor of \(b\) vertex \(z\). Both are degree four. Since \(u\) sees a low vertex it also sees a high vertex, which must be \(q\) by triangle-freeness. Similarly \(z\) sees \(p\). No ordinary vertex sees both highs, since it would need two low neighbors. Delete \(N(a)=\{b,p,u\}\). The other three degree-four neighbors of \(q\) all retain their degree. They miss \(b\), which sees only \(z\) among the ordinary vertices, and they miss \(p\) and \(u\). This gives three degree-four vertices in the thirteen-vertex remainder, a contradiction.

The bound is attained even with independence at most seven. For example, take the circulant on sixteen vertices with steps \(\pm1,\pm4\). It is triangle-free, 4-regular and nonbipartite. An independent half in a regular graph would force the complementary half to be independent. For this graph, a subset of size nine, ten or eleven retains at least \(32-4(16-k)\) edges, which suffices for the stated local bounds.

## Structure in the 24-vertex graph

With the sixteen-vertex bound improved from 31 to 32, the degree-seven cost in the order-24 deletion argument increases from 80 to 81. Assume the graph has maximum degree seven and exactly 75 edges. The degree and cost sums give \(4n_4+n_5+n_7\le6\) and \(n_7-n_5-2n_4=6\). The usual degree window starts at four. Therefore there are six degree-seven vertices and eighteen degree-six vertices.

A degree-seven vertex has at most one degree-seven neighbor, since its neighbors have degree sum at most \(75-32=43\). A degree-six vertex has at most two, since its neighbors have degree sum at most \(75-37=38\). Counting edges between the two degree classes shows that the six high vertices induce a perfect matching and every ordinary vertex sees exactly two high vertices. The ordinary graph is 4-regular.

The two high neighbors of an ordinary vertex belong to distinct matched pairs. Represent that ordinary vertex by an edge in a multigraph on the six high vertices. Every pair in distinct matching edges has at least one such ordinary common neighbor, by maximal triangle-freeness. Thus the multigraph is the simple graph \(K_{2,2,2}\) plus a loopless 2-regular multigraph on the same vertices, with the same restriction on its permitted edges.

The surplus multigraph has no triangle. Such a triangle would use one vertex from each matched pair, and its three vertices would have six ordinary vertices whose high-neighbor pairs lie entirely in that transversal. Those six are independent since any two two-subsets of a three-set intersect. They also miss the complementary high transversal, which is an independent triple. This would give an independent nine-set.

## The four surplus patterns

Label the matched pairs \(01,23,45\), and assign the ordinary labels 6 through 23 by sorting the twelve permitted high-neighbor pairs lexicographically and taking their multiplicities. In the surplus multigraph, three double edges must connect the three pairs cyclically. In the case of a four-cycle and one double edge, the double edge meets two of the matched pairs, and the two vertices of the remaining pair must lie opposite each other on the four-cycle. Each case is unique up to relabeling.

For a six-cycle, at least one matched pair is opposite in the cycle. Otherwise all matched pairs would connect positions of distance two, requiring a matching within each of the two three-element parity classes of cycle positions. Fix an opposite pair. Each of the two paths of length three between its endpoints contains one vertex of each of the two other matched pairs. The two possible orders of those labels give the two remaining patterns. Representatives of the four cases follow, with multiplicity two indicated by \(2\times\).

| Case | Surplus edges |
|---|---|
| 0 | \(2\times05,2\times13,2\times24\) |
| 1 | \(2\times05,12,13,24,34\) |
| 2 | \(04,05,12,13,25,34\) |
| 3 | \(03,05,12,14,25,34\) |

Two ordinary vertices can be adjacent only if their high-neighbor pairs are disjoint. Form the upper graph of each case by including all such possible ordinary edges, along with the prescribed high matching and all prescribed high–ordinary edges.

In cases 0 and 1 the following twelve-sets have respectively ten and eleven edges even in the upper graphs:

- Case 0. \(\{0,1,3,5,6,8,12,16,18,19,20,21\}\).
- Case 1. \(\{1,2,3,4,6,7,8,9,10,11,17,20\}\).

In cases 2 and 3, each indicated twelve-set has exactly twelve possible edges in the upper graph. If every twelve-set in the original graph were dense, every possible edge in each of these sets would have to be present. The pairs of sets force vertex 6 to have five ordinary neighbors in either case:

| Case | Twelve-set | Forced ordinary neighbors of 6 in the set |
|---|---|---|
| 2 | \(\{1,2,3,5,6,7,8,9,16,18,21,22\}\) | \(16,21,22\) |
| 2 | \(\{0,1,2,3,4,6,10,11,17,19,20,23\}\) | \(17,23\) |
| 3 | \(\{0,3,4,5,6,12,13,15,17,18,19,20\}\) | \(15,17\) |
| 3 | \(\{1,2,4,6,7,8,9,10,11,21,22,23\}\) | \(21,22,23\) |

This contradicts its ordinary degree of four. Thus all four cases are excluded. The finite-table Lean proof is in Erdos128Order24SeventyFiveCases.lean. Combined with the degree-eight exclusion, the 24-vertex edge floor rises from 75 to 76.
