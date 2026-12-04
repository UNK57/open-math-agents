# Erdős 128, constraints when the independence number is at most eight

Let \(G\) be a maximal triangle-free graph on 24 vertices such that every twelve-set induces at least twelve edges and \(\alpha(G)\le8\). Passing to a maximal triangle-free supergraph preserves these assumptions. The maximum degree is at most eight, and the degree-three argument gives minimum degree at least four. The maximum degree is at least six, by the calculation below.

For any vertex \(v\), write \(I=N(v)\), \(d=|I|\), and \(H=V\setminus(I\cup\{v\})\). The set \(I\) is independent. The graph on \(H\) has independence number at most seven because \(v\) can be added to any independent subset of \(H\). Every vertex of \(H\) has a neighbor in \(I\) by maximal triangle-freeness. Every nine-set in \(H\) has at least three edges, every ten-set has at least seven, and every eleven-set has at least twelve. In each case add \(v\) and use the corresponding bound in the full graph.

In the case \(d=8\), a vertex \(u\in I\) has at most four neighbors in \(H\) whose degree into \(I\) is at most three. Otherwise \(I\setminus\{u\}\) together with five such neighbors is a twelve-set. The selected neighbors are independent, and each has at most two edges into the seven retained vertices of \(I\), giving at most ten edges in total. This argument is also a Lean lemma in Erdos128CrossingDegrees.lean.

## A bound on the total number of edges

Using deletion averaging as in GP19991's order-24 degree calculation, define \(L(11)=12\) and \(L(s)=\lceil sL(s-1)/(s-2)\rceil\). For any graph on \(s\) vertices in which every eleven-set has at least twelve edges, its total number of edges is at least \(L(s)\). Indeed every edge survives in \(s-2\) of the \(s\) single-vertex deletions. The values for \(s=11,\ldots,19\) are
 \(12,15,18,21,25,29,33,38,43\).

Write \(m=e(G)\). Because \(I=N(v)\) is independent, its deletion removes exactly \(\sum_{u\in I}d(u)\) edges. The remainder is \(H\) and the isolated vertex \(v\). Thus
\[
m\ \ge\ \sum_{u\in N(v)}d(u)+L(23-d(v)).
\]
Summing over \(v\) yields \(24m\ge \sum_v\bigl(d(v)^2+L(23-d(v))\bigr)\). For \(d=4,5,6,7,8\) the terms on the right are \(59,63,69,78,89\), each at least \(6d+33\). Therefore \(24m\ge12m+24\cdot33\), giving \(m\ge66\). A graph with maximum degree at most five has at most sixty edges.

The refinements in Erdos128Order24DegreeSeven.md, Erdos128Order24Deletion.md and Erdos128RemoteSeventeenThirtySeven.md improve this total bound to 75. They exclude maximum degree six, leaving the degree-seven and degree-eight branches. At 75 edges the degree counts satisfy \(4n_4+n_5+3n_8\le6\).

## Completeness of the fixed-neighborhood SAT model

The root is a vertex of maximum degree \(d\), where \(d\in\{7,8\}\). The root, its independent neighborhood \(I\), and its nonneighbors \(H\) have fixed disjoint labels. All other edges are variables. The model enforces the triangle condition, degree bounds, maximal triangle-freeness and the edge-count constraints above. A lexicographic maximum of the crossing matrix over all relabelings of \(I\) and \(H\) simultaneously satisfies the row and column symmetry conditions. Independent nine-sets and sparse sets of sizes ten, eleven or twelve yield valid incremental cuts. The special cuts on \(H\) use the stronger bounds obtained by adding the root.

As an independent check on the size of the remaining search, every possible \(G[H]\) admits a maximal triangle-free completion on the same labels. The completion still satisfies the three local edge bounds in \(H\) and has independence number at most seven. Filtering the House of Graphs catalogues by these conditions gives 3,120 possible completions on 15 vertices and 9,205 on 16 vertices.
