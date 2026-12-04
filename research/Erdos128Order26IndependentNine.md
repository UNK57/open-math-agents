# Erdős 128, the independent-nine and degree-nine branches at order 26

In the order-26 counterexample setup, the independent-ten case is excluded, and the eleven-set and twelve-set floors are four and nine. For an independent nine-set \(I\), every outside vertex has at least one crossing neighbor. Let a vertex be small when its crossing degree is at most three. There are at most eight small outside vertices, since a triangle-free graph on nine vertices contains an independent four-set, which together with \(I\) would have at most twelve edges. There are at most two outside vertices of crossing degree at most two, since three would extend \(I\) to a twelve-set with at most eight edges. At most one vertex has crossing degree one by the eleven-set floor.

If vertices of crossing degrees one and two both exist, they are adjacent by the eleven-set floor on \(I\) with the pair. Then no vertex of crossing degree three can exist: adding it and the pair would give a twelve-set with crossing sum six and at most two outside edges. In the other cases the total deficit below crossing degree three is at most two. If there are \(b\) outside vertices and the case with both a one and a two is absent, their total crossing is therefore at least \(4b-8-2\). The exceptional case has crossing sum at least \(3+4(b-2)\), which is larger for \(b=16,17\).

## An independent nine-set requires at least 87 total edges

For any independent nine-set the seventeen outside vertices have total crossing \(x\ge58\) and span \(y\ge27\) edges, by averaging the thirteen-set bound from order thirteen to seventeen. If \(m=x+y\le86\), there are two possible values of \(y\), namely 27 or 28. Each outside vertex has degree at most \(y-23\) in the outside graph, since deleting it leaves a sixteen-vertex graph with at least 23 edges. We now show \(x+y\ge87\) even under these small values of \(y\).

Write \(t\) for the number of crossing-degree-three vertices. A crossing-degree-one vertex has at most one nonneighbor of crossing degree three, since two such nonneighbors would give at most eight edges together with it and \(I\) on twelve vertices. Thus \(t\le y-22\) if there is a one. A crossing-degree-two vertex has at most two nonneighbors of crossing degree three, since otherwise the three nonneighbors and that low vertex would yield a thirteen-set of at most thirteen edges, even if the three induce two edges. Thus \(t\le y-21\) if there is a two.

If there are two vertices of crossing degree two and they miss each other, each must see every vertex of crossing degree three, to reach nine edges in the corresponding twelve-set. Then \(t\le y-23\). If they are adjacent, every crossing-degree-three vertex sees exactly one of them for the same reason. Each low vertex must see at least \(t-2\) of the crossing-degree-three vertices, so \(t\le4\).

For \(y=27,28\), these inequalities imply the required bounds on \(x\) as follows.

- If no vertex has crossing degree below three, then \(x\ge60\).
- A single one and no two gives \(x\ge65-t\ge87-y\).
- A single two and no one gives \(x\ge66-t\ge87-y\).
- For two twos, \(x\ge64-t\). If they miss each other use \(t\le y-23\); if they are adjacent use \(t\le4\).
- A one and a two give \(x\ge63\) since no crossing-degree-three vertex is possible.

Thus a counterexample with 84, 85 or 86 edges has independence number at most eight.

## Degree nine requires at least 93 edges

If a vertex \(v\) has degree nine, use its independent neighborhood for \(I\). Excluding the root, there are sixteen outside vertices, all of positive crossing degree by maximality. The bound just proved on crossing counts gives at least \(4\cdot16-10=54\) crossing edges from those sixteen vertices. They span at least thirty edges by the sixteen-vertex bound applied to the proper nonneighborhood. Adding the nine edges incident to the root gives at least 93 edges in total. Therefore every counterexample through 92 edges has maximum degree at most eight.
