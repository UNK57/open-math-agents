# Erdős 128, three edges on every ten-set

Suppose \(G\) is a triangle-free graph on 24 vertices such that every twelve-set induces at least twelve edges. Then every ten-set induces at least three edges.

I use three earlier deductions. Every independent set has size at most nine. Relative to any independent nine-set, at most one outside vertex has at most three neighbors in it. Every eleven-set has at least seven edges. The corresponding lemmas are in Erdos128CrossingDegrees.lean. GP19991 established the earlier lower bound of two edges on every ten-set.

## The graph outside a two-edge ten-set

Suppose \(S\) has ten vertices and exactly two edges, and put \(O=V(G)\setminus S\). Extending \(S\) by one vertex shows that every vertex of \(O\) has at least five neighbors in \(S\). Two adjacent vertices in \(O\) have disjoint neighborhoods in \(S\). Thus both have exactly five neighbors and these two five-sets are complementary.

Complete each pair of complementary five-neighborhood classes in \(O\) to a complete bipartite graph. This adds no triangle. A triangle entirely outside \(S\) would require three patterns that are pairwise complementary, and an added edge has no common neighbor in \(S\). The twelve-set condition and the two edges of \(S\) persist. Work in the completed graph from here on. Its induced graph on \(O\) consists of vertex-disjoint complete bipartite components and isolated vertices. Both sides of any nontrivial component have size at most four. Each side, together with the five-neighborhood of the opposite side, is independent.

Write \(m=e(G[O])\). Each thirteen-subset of \(O\) contains at least fifteen edges, since summing over its thirteen twelve-subsets gives \(11e\ge13\cdot12\). Summing over the fourteen thirteen-subsets of \(O\) gives \(12m\ge14\cdot15\), so \(m\ge18\). Also, in any component \(K_{p,q}\) with \(2\le p\le q\), deleting two vertices from the side of size \(p\) shows \(m-2q\ge12\).

## The component alternatives

Either there is a \(K_{4,4}\), or there are two distinct components such that one has both sides of size at least three and the other has a side of size at least three.

If no component has both sides of size at least three, its edge count is at most \(4/3\) of its vertex count. Thus \(m\le18\). A \(K_{2,4}\) is impossible by the deletion inequality. Every other component in this case has edge count at most \(6/5\) of its vertex count, forcing \(m\le16\). Otherwise choose a component with both sides of size at least three. In the absence of a \(K_{4,4}\) its type is \(K_{3,3}\) or \(K_{3,4}\). If all other components have sides of size at most two, their edge count is at most their vertex count. For \(K_{3,3}\) this gives \(m\le9+8=17\). For \(K_{3,4}\) it gives \(m\le12+7=19\), contradicting the deletion bound \(m\ge20\).

## Excluding both alternatives

With a \(K_{4,4}\), let its two sides be \(X,Y\), with neighborhoods \(P,S\setminus P\) respectively. Both \(P\cup Y\) and \((S\setminus P)\cup X\) are independent nine-sets. Any nonisolated vertex \(w\) in the other components has five neighbors in \(S\) and none in \(X\cup Y\). Thus it has at most three neighbors in at least one of the two independent nine-sets. Each nine-set has at most one such outside vertex. At most two vertices outside the \(K_{4,4}\) are nonisolated in \(G[O]\). This gives \(m\le16+1=17\).

In the other alternative, select three vertices from a side of the second component that has size at least three. Write \(P\) for their common neighborhood in \(S\). Select three vertices in one side of the first component, with common neighborhood \(R\). Its two sides correspond to complementary five-sets, so choose the side giving \(k=|P\cap R|\ge3\). The patterns are from different components, so \(P\ne R\) and \(k\le4\). The six selected outside vertices are independent. Of the vertices of \(S\), exactly \(k\) see none of them, and \(10-2k\) see exactly three of them. Take the \(k\) vertices with no incidences and \(6-k\) with three incidences. This is possible for \(k=3,4\). The resulting twelve-set has at most \(3(6-k)+2\le11\) edges, a contradiction.

This proves the claim. The component arithmetic and final witness sizes are checked in Erdos128Order24TenComponents.lean. The completion and its graph interpretation are described above.
