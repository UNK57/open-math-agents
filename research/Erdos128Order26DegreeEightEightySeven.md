# Erdős 128, the degree-eight branch at 87 edges

Let \(G\) be an edge-maximal triangle-free graph on 26 vertices in which every 13-set induces at least fourteen edges. Suppose \(G\) has 87 edges and has a vertex of degree eight. We extend the [previous exclusion through 86 edges](Erdos128Order26DegreeEight.md) to this case.

Let \(I\) be the independent neighborhood of that vertex and \(H\) its seventeen proper nonneighbors. Let \(x\) be the total number of edges from \(H\) to \(I\), and let \(y=e(H)=79-x\). The earlier local bounds give \(y\ge34\) and maximum degree at most \(y-30=49-x\) in \(H\). All crossing degrees in \(H\) are positive. Denote by \(n_1,n_2,t\) the counts of vertices of crossing degree one, two and three. The arguments in the earlier degree-eight proof give \(n_1\le3\) and \(n_1+n_2\le7\), from the nine-edge floor on twelve-sets and the fourteen-edge floor on thirteen-sets. Thus

\[
51-2n_1-n_2\le x\le45,\qquad
t\ge68-3n_1-2n_2-x.
\]

## No ones

There are either six or seven twos. Let \(L\) be their induced graph. Every five-set of \(L\) has at least four edges by its union with \(I\). Also \(L\) has no independent four-set by the twelve-set bound, so its maximum degree is at most three. A triangle-free graph on six vertices has an independent triple by the six-vertex Ramsey argument. If every other vertex completes that triple to a four-set with at least three edges, the six vertices induce \(K_{3,3}\). Consequently there is a four-set with at most two edges unless the graph is \(K_{3,3}\).

With six twos we have \(x=45,y=34,t=11\), and the degree cap in \(H\) is four. Averaging over five-sets gives \(e(L)\ge6\). At six edges the five-set bound gives maximum degree two, so \(L\) is a six-cycle. Deleting any prescribed vertex of the cycle and a nonneighbor leaves a four-set with two edges. Therefore a three with at most one neighbor in \(L\) misses some four-set with two edges. The three and such a four-set, with \(I\), span at most thirteen edges. This would require all eleven threes to send two or more edges to \(L\), which has only twelve free incidences. If \(e(L)\ge7\), then fewer than eleven edges run from \(L\) to the threes, and some three misses \(L\). If \(L\ne K_{3,3}\), use this three with a four-set in \(L\) of at most two edges. If \(L=K_{3,3}\), its capacity to the threes is only six. Two threes missing \(L\) and an independent triple in \(L\) complete \(I\) with twelve crossing and at most one outside edge.

With seven twos we have \(x\ge44\), degree cap five in \(H\), and at least nine threes. The earlier argument gives \(e(L)\ge10\), while maximum degree three gives \(e(L)\le10\). All its vertices therefore have degree two or three. Deleting any one leaves at most eight edges in six vertices, and hence a four-set of at most two edges. It follows that every three sees at least two twos. This demands at least eighteen incidences and there are at most \(7\cdot5-20=15\).

## One one

Let \(p\) be the one. There are four to six twos. The vertex \(p\) misses at most three twos, since four misses with \(I,p\) give at most thirteen edges by Mantel on four vertices. It sees at most three twos, since any four it sees are independent and the corresponding thirteen-set has just thirteen edges. Write \(D\) for the twos it sees and \(E\) for the twos it misses.

If \(|E|=3\), the twelve-set with \(I,p,E\) forces \(E\) to be a path. Each endpoint sees all of \(D\), since adding any member of \(D\) to that twelve-set requires two further edges beyond its edge to \(p\). Each three must see \(p\) or an endpoint of the path, since replacing that member of \(D\) by a three requires at least two outside edges from the three. With six twos the three chosen vertices \(p\) and the endpoints have at most \(3(49-x)-11\) free incidences, using \(|D|=3\). For \(x=43,44,45\) these are bounded by \(7,4,1\), fewer than the respective minima \(10,9,8\) for the count of threes. With five twos the degree cap is at most five, \(|D|=2\), and the capacity is at most seven for at least ten threes. With four twos the degree cap is four, \(|D|=1\), and the capacity is at most seven for twelve threes.

If there are five twos with \(|D|=3\), the pair \(E=\{a,b\}\) is nonadjacent and receives at least five edges from \(D\), by the argument in the earlier proof. Here the degree cap in \(H\) is at most five. Thus at most seven threes meet one of \(p,a,b\), leaving at least three that miss them. For each such three \(z\) and each \(w\in D\), the 13-set with \(I,p,a,b,w,z\) has ten crossing edges, and at most three outside edges before counting \(z\). The edge \(zw\) must exist. This demands at least nine edges when \(D\) can send at most \(3\cdot5-3-5=7\).

If there are four twos and \(|D|=2\), the 13-set with \(I,p,D,E\) requires at least \(3-e(E)\) edges from \(D\) to \(E\). The available capacity from \(p\) and the two members of \(E\) to the threes is at most seven, counting the edges from \(D\) and the possible edge internal to \(E\). Every three missing those vertices must see both members of \(D\). In fact with \(I,p,E\), any one member of \(D\) and the three, the crossing total is ten and there are at most three outside edges before the three is counted. Here there are twelve threes, so at least five miss \(p\) and \(E\), which demands ten edges to \(D\). With degree cap four and at least two edges to \(E\), \(D\) can send at most four.

If there are four twos with \(|D|=3\), the remaining two sends at least two edges to \(D\) by the 13-set with \(I,p,D\) and that vertex. Every three must see one of \(p\) and \(D\), since using the three in place of that remaining two leaves ten crossing edges and three outside edges before that three is counted. Their capacity is at most \((4-3)+(3\cdot4-3-2)=8\), for twelve threes.

## Two ones

Let the ones be \(p,q\). With two twos, \(x=45,y=34,t=13\). Write \(F\) for the four low vertices. For each three \(z\) the thirteen-set with \(I,F,z\) has nine crossing edges, so \(z\) sends at least \(5-e(F)\) edges to \(F\). The total demand \(13(5-e(F))\) exceeds the capacity \(16-2e(F)\) for every \(e(F)\le4\).

If there are at least three twos, any three of them induce \(K_{2,3}\) together with \(p,q\), by the crossing sum of eight and the equality case of Mantel on five vertices. Suppose first that \(p,q\) miss each other. Let \(D\) be the common neighbors of \(p,q\) among the twos. There is at most one exceptional two outside \(D\). A three missing \(p,q\) sees all but at most one member of \(D\), since the thirteen-set with \(I,p,q\), that three and any two that miss it would span only thirteen edges.

If there is an exceptional two \(r\), then it is adjacent to all of \(D\) and misses \(p,q\), using \(K_{2,3}\) with any two members of \(D\). A three \(z\) missing \(p,q\) sees at least one member of \(D\), so cannot see \(r\). The set \(I\cup\{p,q,r,d,z\}\) for any \(d\in D\) has nine crossing edges and at most four outside edges, a contradiction. Thus every three meets \(p\) or \(q\). Writing \(h=49-x\), there are at most \(2(h-|D|)\) available incidences. This is less than \(62-2n_2-x\), the lower bound on the number of threes, in every allowed pair \((n_2,x)\).

If all twos lie in \(D\), at least \(t-2(h-n_2)\) threes miss \(p,q\), and each then sends at least \(n_2-1\) edges to \(D\). The demand exceeds the capacity \(n_2(h-2)\) in every allowed pair \((n_2,x)\), with the following refinement at \((5,42)\). Here \(e(H)=37\). If either \(p\) or \(q\) has degree seven in \(H\), removing it leaves a sixteen-vertex graph with thirty edges. A second deletion leaves at least 25 edges, so the other endpoint has degree at most five, retaining all its neighbors since the endpoints miss each other. If neither endpoint has degree seven, both have degree at most six. In either case their free capacity is at most two rather than four. The case \(h<n_2\) is impossible directly.

If \(p,q\) are adjacent, every two sees exactly one endpoint, with at most two at either endpoint. Twos at opposite endpoints are adjacent to one another by the \(K_{2,3}\) condition. If a three misses both endpoints, the thirteen-set with \(I,p,q\), that three and the two twos at a common endpoint requires it to see both twos. When there are four twos, it would then see all four, including an adjacent pair. The endpoints have at most \(2(h-1)-4\) available incidences, fewer than the number of threes. When there are three twos, the two twos at the common endpoint have capacity at most \(2(h-2)\), counting their edges to that endpoint and to the opposite two. More than \(h-2\) threes miss both endpoints, which exceeds this capacity.

## Three ones

There cannot be two twos, since those with the three ones and \(I\) would span at most \(7+6=13\) edges. If there is one two, the low four and any three must form \(K_{2,3}\), giving at least two edges from each three to the low four. The at least twelve threes require at least 24 edges, whereas the maximum degree in \(H\) is at most five. With no twos we have \(x=45,y=34,t=14\). At least two threes miss all three ones, which have a combined degree of at most twelve. Adding these five vertices to \(I\) supplies nine crossing edges and at most three outside edges, again a contradiction.

The companion Lean file verifies the crossing-count ranges and the incidence inequalities for the cases above.
