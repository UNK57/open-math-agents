# Erdős 128, two complementary components outside a large independent set

Let \(G\) be a triangle-free graph on \(4k\) vertices, and let \(I\) be an independent set with \(|I|=a\ge36k/25\), or at least \(9/25\) of the vertices. Suppose every vertex outside \(I\) has at least \(a/2\) neighbors in \(I\). Consider the graph on the outside vertices after completing edges between all pairs of complementary neighborhoods of size \(a/2\) in \(I\).

**Claim.** Suppose the completed outside graph has two distinct biclique components. If the smaller side of the first and the larger side of the second have combined size at least \(k\), then the original graph has a sparse half.

An outside edge can only join two complementary neighborhoods of size \(a/2\). Its endpoints have disjoint neighborhoods by triangle-freeness, and both sizes are at least \(a/2\). Completing these edges adds no triangle. Any putative third outside vertex adjacent to both would have a neighborhood in \(I\) disjoint from all of \(I\), and endpoints of a completed edge have no common neighbor in \(I\). Thus the completed outside graph consists of isolates and bicliques of complementary neighborhood types.

Choose \(y\) vertices from the larger side of the second biclique. Write \(P\) for the common neighborhood of that side in \(I\). In the first biclique choose the side whose common neighborhood \(R\) satisfies \(s=|P\cap R|\ge a/4\). This is possible because its two neighborhoods are complementary. Take \(x\) vertices from that side, with \(x+y=k\), using the lower bound on the smaller side of the first biclique to ensure the choice is possible. The selected \(k\) outside vertices form an independent set. Since \(|P|=|R|=a/2\), the \(a\) vertices of \(I\) have the following incidences with the selected set:

- \(s\) vertices have no incidences.
- \(a/2-s\) vertices each have \(x\) incidences and another \(a/2-s\) each have \(y\).
- \(s\) vertices each have \(x+y=k\) incidences.

Choose \(k\) vertices of \(I\) with the fewest incidences. If they can all be chosen without using doubly incident vertices, at most \((k/2)(k-s)_+\) edges are added. The average cost of any initial segment of the ordered singly incident vertices is at most their overall average \(k/2\). If doubly incident vertices are needed, the count is exactly \(k(k-a/2)\). The first bound is at most \(8k^2/25\) since \(s\ge9k/25\), and the second is at most \(7k^2/25\) since \(a\ge36k/25\). Both are at most \((4k)^2/50\). The resulting \(2k\)-set remains sparse when passing back to the original graph.

The two integer comparisons are verified in the companion Lean file Erdos128TwoComplementaryBlocks.lean. The graph-to-completion argument is given above. This is a sufficient structural condition in the general problem. It also identifies what a counterexample under the stated crossing-degree hypothesis would have to avoid.
