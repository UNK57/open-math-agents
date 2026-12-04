# Erdős 128, necessary conditions at a weighted local maximum

Let \(G\) be a finite simple triangle-free graph and let \(w_i>0\) be vertex weights with sum one. For a vector \(s\) write

\[
E(s)=\sum_{\{i,j\}\in E(G)}s_i s_j,\qquad
d_s(i)=\sum_{j\sim i}s_j,\qquad
C(a,s)=\sum_i a_i d_s(i).
\]

A feasible half satisfies \(0\le s\le w\) and \(\sum_i s_i=1/2\). Write \(\beta(w)=\min_s E(s)\). This is the weighted formulation used by [Norin–Yepremyan](https://arxiv.org/abs/1311.5818) and [Razborov](https://arxiv.org/abs/2104.09406). The argument below concerns arbitrary finite supports. It uses no graph catalogue or bound on the number of vertices.

## Removing a small amount of any prescribed weight distribution

Suppose \(w\) is a local maximizer of \(\beta\) within the probability simplex, and put \(b=\beta(w)\). For every probability distribution \(z\) on the vertices there is a minimizing half \(s\) such that

\[
C(a,s)\ge 2b\qquad\text{for all }0\le a\le z,\ \sum_i a_i=1/2.
\tag{1}
\]

Indeed, for sufficiently small \(\varepsilon>0\) the capacities \(w-\varepsilon z\) are nonnegative. Normalize them by dividing by \(1-\varepsilon\), take a minimizing half, and multiply it by \(1-\varepsilon\) to get \(y_\varepsilon\). Then \(\sum_i(y_\varepsilon)_i=(1-\varepsilon)/2\) and \(E(y_\varepsilon)\le (1-\varepsilon)^2 b\) by local maximality. For every \(a\) as in (1), the vector \(y_\varepsilon+\varepsilon a\) is a feasible half of \(w\). Consequently

\[
b\le E(y_\varepsilon+\varepsilon a)
  =E(y_\varepsilon)+\varepsilon C(a,y_\varepsilon)+\varepsilon^2 E(a)
  \le (1-\varepsilon)^2 b+\varepsilon C(a,y_\varepsilon)+\varepsilon^2 E(a).
\]

The sequence of \(y_\varepsilon\) along any positive \(\varepsilon\to0\) has a convergent subsequence in the compact box \([0,w]\). Its limit \(s\) is a feasible half and has \(E(s)\le b\), hence is minimizing. Along the same subsequence, for each fixed \(a\) let \(\varepsilon\to0\) in \(C(a,y_\varepsilon)\ge (2-\varepsilon)b-\varepsilon E(a)\). This gives (1) for every \(a\), using one common minimizing half for the chosen \(z\).

In particular, given any two vertices \(u,v\), some minimizing half satisfies \(d_s(u),d_s(v)\ge4b\) simultaneously. Use the probability distribution with half its mass on each and apply (1) to the two admissible choices of \(a\). For arbitrary \(z\), (1) controls the average degree into \(s\) on the cheapest half of the mass of \(z\), which is stronger than controlling the mean degree on all of \(z\).

## A positive local maximum has multiple minimizing halves

Assume \(b>0\) and for contradiction that there is a unique minimizing half \(s\). The single-vertex distributions in (1) give \(d_s(i)\ge4b\) for all \(i\). Since \(\sum_i s_i d_s(i)=2b\), equality holds wherever \(s_i>0\).

No positive coordinate of \(s\) is fractional. Otherwise choose such an \(i\). Its degree into \(s\) is positive, so it has a neighbor \(j\) with \(s_j>0\). Moving weight \(t>0\) from \(j\) to \(i\) changes the energy by \(t(d_s(i)-d_s(j))-t^2=-t^2\), a contradiction. Let \(A\) be the support of \(s\), so \(s=w\) on \(A\), \(s=0\) off \(A\), and \(w(A)=1/2\). Each vertex off \(A\) in fact has degree into \(s\) strictly greater than \(4b\). Equality would again allow a transfer from an occupied neighbor to that vertex, as (w_i>0\) for each vertex.

The strict degree gap persists for occupancy vectors near \(s\). For nearby capacities \(w'\) with \(w'(A)=1/2\), every minimizing half is near \(s\). Otherwise there is a sequence \(w'\to w\) with minimizers staying away from \(s\). Its convergent subsequence limits to a feasible half of \(w\) with energy at most \(b\), since the candidate supported fully on \(A\) has energy tending to \(b\). This contradicts uniqueness. A nearby minimizer placing positive weight on a vertex off \(A\) leaves a vacancy at some vertex in \(A\). Moving a small amount of weight from the first to the second strictly lowers the energy by the degree gap. Hence the minimizing half at every sufficiently nearby such \(w'\) takes the full capacity on \(A\).

The energy of \(G[A]\) as a function of its capacities of total mass \(1/2\) therefore has a local maximum at \(s\). This forbids an induced triple in \(A\) with exactly one edge \(uv\) and an isolated third vertex \(x\). Increase the capacities at \(u,v\) by \(t\) and decrease the one at \(x\) by \(2t\). The linear term vanishes because all three occupied degrees equal \(4b\). The quadratic term is \(t^2>0\). For a triangle-free graph with a positive edge, the absence of such a triple forces a complete bipartite graph. To see this, fix an edge \(uv\). Every vertex of \(A\) belongs to one of the two disjoint independent sets \(N_A(u),N_A(v)\) by the triple condition and triangle-freeness. If \(p\in N_A(u)\) and \(q\in N_A(v)\) miss each other, the triple \(p,q,u\) has exactly the edge \(pu\). It follows that all edges between the two independent sets exist.

Constant degree into \(s\) forces both bipartition classes of \(A\) to have weight \(4b\), hence each weighs \(1/4\). Any vertex outside \(A\) can meet at most one class, otherwise it makes a triangle with the complete bipartite graph. Its degree into \(s\) is at most \(1/4=4b\), contradicting the strict degree gap.

## Two minimizing halves differ on the endpoints of an edge

There is a stronger consequence. At a positive local maximum, there are minimizing halves \(s,t\) such that \(C(s,t)>2b\). Their coordinate differences are therefore supported on a set containing an edge.

Let \(\mathcal M\) be the compact set of minimizing halves. For any \(s,t\in\mathcal M\), the midpoint has energy \(b/2+C(s,t)/4\ge b\). If every pair has \(C(s,t)=2b\), the same quadratic identity along the full segment shows that \(\mathcal M\) is convex. Thus the set of occupied degree vectors \(\{d_s:s\in\mathcal M\}\) is convex and compact. From (1) with \(a=z/2\), for every probability distribution \(z\) there is an \(s\in\mathcal M\) such that \(\sum_i z_i d_s(i)\ge4b\). By finite-dimensional convex separation, some \(s_0\in\mathcal M\) has \(d_{s_0}(i)\ge4b\) simultaneously at all vertices. Otherwise a separating functional between the compact degree-vector set and the closed orthant \(\{d:d_i\ge4b\}\) gives a nonnegative vector \(z\), which can be normalized to contradict that inequality.

The transfer argument above implies that \(s_0\) is saturated on its support and has a strict occupied-degree gap below every vertex outside its support. This makes \(s_0\) an isolated minimizing half: any other sufficiently close candidate has positive weight outside the support and a vacancy inside, and a transfer strictly lowers its energy. Since \(\mathcal M\) is convex, \(s_0\) would be the unique minimizing half, which is impossible by the previous argument. Some pair therefore has \(C(s,t)>2b\). For this pair \(E(s-t)=2b-C(s,t)<0\), so at least one edge has both endpoints in the support of \(s-t\).

These are necessary conditions for an optimization approach to the general conjecture. They leave open how to bound the minimum when the optimizing halves exhibit this strict separation. The companion Lean file verifies the quadratic identities and the compactness argument for (1), with the local maximality hypothesis stated along the normalized capacity path. The graph argument and convex-separation step for the strict inequality are given in prose.
