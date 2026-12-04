# Erdős 128, redistribution inside a fractionally occupied set

Let \(G\) be a finite triangle-free graph with nonnegative vertex weights \(w_i\) of total mass one. Write \(E(s)=\sum_{ij\in E(G)}s_i s_j\), with each edge counted once, and let \(\beta\) be the minimum of \(E(s)\) over \(0\le s\le w\) of mass one half. The results here hold for arbitrary finite support. The second section extends Razborov's sparse-density range by an explicit amount. The target \(\beta\le1/50\) at higher densities remains open.

## Uniform fractional occupation can be improved

Suppose a feasible half \(s\) assigns the same fraction \(p\) of the available weight to each member of a set \(C\). Let \(c=w(C)>0\), and let \(Y=E(w\boldsymbol{1}_C)\). There is a feasible half \(s'\) that agrees with \(s\) outside \(C\), of cost

\[
E(s')\le E(s)-2\min(p,1-p)^2\frac{Y^3}{c^4}.
\tag{1}
\]

The claim is immediate if \(Y=0\). Otherwise choose a positive-mass subset \(H\subseteq C\) maximizing its weighted edge mass per unit vertex weight, say \(k=E(w\boldsymbol{1}_H)/w(H)\ge Y/c\). Zero-weight vertices may be discarded. Every vertex of \(H\) has weighted degree \(d_H(v)\ge k\) in \(H\): deleting a vertex of lower degree would increase the ratio. The weighted mean of \(d_H\) in \(H\) is \(2k\). Define

\[
L_v=\sum_{u\in N_H(v)}w_u(d_H(u)-k).
\]

Its mean over \(v\) with probability \(w_v/w(H)\) is the corresponding mean of \(d_H^2-kd_H\), at least \(2k^2\) by the square-mean inequality. Choose \(v\) with \(L_v\ge 2k^2\) and set \(D=N_H(v)\). The set \(D\) is independent, its weight \(r=d_H(v)\) is at least \(k\), and

\[
\sum_{u\in D}w_u d_C(u)\ge kr+L_v\ge (Y/c)r+2k^2.
\]

Use the signed direction \(y_i=w_i(\boldsymbol{1}_D(i)-(r/c)\boldsymbol{1}_C(i))\), of total mass zero. Independence of \(D\) gives

\[
E(y)=-\frac rc\sum_{u\in D}w_u d_C(u)+\frac{r^2}{c^2}Y
\le -\frac{2k^3}{c}\le -\frac{2Y^3}{c^4}.
\]

Both \(s+\theta y\) and \(s-\theta y\) are feasible for \(\theta=\min(p,1-p)\), since \(|y_i|\le w_i\) on \(C\). Choose the sign whose linear change in energy is nonpositive. This proves (1), including when the weighted degrees into \(s\) are constant throughout \(C\).

## A stronger correction under degree control

If the degrees \(d_H(i)\) of the ratio-maximizing set \(H\) are at most \(8k\), one can choose \(v\) with \(rL_v\ge 4k^3\), hence \(E(y)\le -4Y^3/c^4\). To see this, write \(\mu_i=w_i/w(H)\) and \(x_i=d_H(i)/(2k)\), so \(\mathbb E_\mu x=1\) and \(1/2\le x_i\le4\). Sample an ordered edge of \(H\) with probability proportional to the product of its endpoint weights. Each endpoint has marginal \(\mu_i x_i\). Jensen's inequality for the exponential gives

\[
\mathbb E_{ij\text{ edge}} x_i x_j\ge \exp\bigl(2\mathbb E_\mu[x\log x]\bigr)
\ge 1+\tfrac12\operatorname{Var}_\mu(x).
\]

The second step holds because on \(0<x\le4\), Taylor's integral formula and Jensen's inequality give

\[
x\log x-x+1=(x-1)^2\int_0^1\frac{1-t}{1+t(x-1)}\,dt
\ge\frac{3(x-1)^2}{2(x+2)}\ge\frac{(x-1)^2}{4}.
\]

Now the mean of \(r_vL_v\) under \(\mu\) equals \((2k)^3\mathbb E_{ij\text{ edge}} x_i x_j-k(2k)^2\mathbb E_\mu x^2\), which by the displayed inequality is at least \(4k^3\). Use its maximizing vertex as before, bounding \(E(y)\le-rL_v/c\). If the graph has maximum weighted degree at most \(c/2\), then \(r/c\le1/2\), and the admissible amplitude is \(\theta=\min(p,1-p)/(1-r/c)\).

## An increase in the exact sparse-density range

Use \(\rho=2E(w)\), matching [Razborov's normalization](https://arxiv.org/abs/2104.09406). Put \(\rho_0=(33-\sqrt{161})/116\). Then every finite triangle-free graph of density

\[
\rho\le\rho_0+16/13225
\tag{2}
\]

has a half with at most \(n^2/50\) edges. The threshold is about \(0.17631\). We use the intermediate algebraic inequality established in Section 4.3 of Razborov's paper, which bounds its explicit expression \(f(\rho_0,a,b)\) by \(1/50\) for \(0\le b\le a\le1/4\) and \(\rho_0\le a\). His Theorem 3.4 already handles \(\rho\le\rho_0\). His Lemma 4.1 gives \(\beta\le\rho/9\) when the maximum weighted degree is between \(1/4\) and \(1/2\), sufficient in (2), and a neighborhood of weight at least \(1/2\) gives an independent half.

For the remaining range choose a vertex of maximum weighted degree \(a\le1/4\) and a neighbor of largest weighted degree \(b\) among its neighbors. Their neighborhoods \(A,B\) are disjoint independent sets of weights \(a,b\), with residual set \(C\) of mass \(c=1-a-b\ge1/2\). Write \(X=E(A,B)\), \(U=E(A,C)\), \(V=E(B,C)\), and \(Y=E(C)\), where weights are understood. We have \(X+U\le ab\), since each vertex in \(A\) has degree at most \(b\). Write \(P=1-2a\), \(Q=1-2b\), and define

\[
\begin{split}
p_A&=(1/2-a)/c,\quad p_B=(1/2-b)/c,\quad p_0=(1/2-a-b)/c,\\
\lambda_0&=P^2 Q,\qquad \lambda_A=PQ,\qquad \lambda_B=2Pb,\\
\Lambda&=\lambda_0+\lambda_A+\lambda_B,\qquad
\gamma=\frac{PQ(P^2+4ab)}{2c}.
\end{split}
\]

Razborov's three trial halves take all of \(A\), all of \(B\), or all of \(A\cup B\), respectively, with constant fractions \(p_A,p_B,p_0\) of \(C\). Their costs, denoted \(h_A,h_B,h_0\), satisfy

\[
\lambda_0h_0+\lambda_Ah_A+\lambda_Bh_B
=\lambda_0(X+U)+\gamma(V+Y)
\le(\lambda_0-\gamma)ab+\gamma\rho/2.
\tag{3}
\]

Here \(\lambda_0-\gamma=PQ(1-2a-2b)/(2c)\ge0\). The expression on the right divided by \(\Lambda=2P(c+2ab)\) is Razborov's \(f(\rho,a,b)\).

Apply (1) to the first two trial halves, whose common smaller fraction on \(C\) is \(p_A\) because \(p_A+p_B=1\) and \(a\ge b\). The feasible trial half supported only on \(C\) gives \(\beta\le Y/(4c^2)\). Since \(\lambda_A+\lambda_B=P\), the correction to the left side of (3) is at least

\[
2P p_A^2\frac{Y^3}{c^4}\ge \frac{P^3}{2}(4\beta)^3.
\]

Also \(\gamma\le P^3\). After multiplying by \(2c/P\), this inequality follows from \(P^3\ge4abQ\): \(P\ge1/2\), \(4a\le1\), and \(b(1-2b)\le1/8\). Consequently the refinement proves the implicit bound

\[
\Lambda\beta\le(\lambda_0-\gamma)ab + \frac{\gamma}{2}\bigl(\rho-(4\beta)^3\bigr).
\tag{4}
\]

Now assume \(\beta>1/50\). In the ratio-maximizing subset we have \(k\ge Y/c\ge4\beta c\), so \(8k\ge32\beta c> 8/25>1/4\). Thus the strengthened correction applies, as does the larger amplitude because \(a\le1/4\le c/2\). Also \(r/c\ge k/c\ge4\beta\), so the amplitude is at least \(p_A/(1-4\beta)\), with \(1-4\beta>0\) since \(4\beta\le r/c\le1/2\). This multiplies the guaranteed correction in (4) by \(2/(1-4\beta)^2\). The new effective density is at most

\[
\rho-\frac{2(4\beta)^3}{(1-4\beta)^2}<\rho-16/13225\le\rho_0.
\]

Since \(\gamma>0\), Razborov's bound on \(f(\rho_0,a,b)\) gives \(\beta\le1/50\), a contradiction. This proves (2). For an unweighted graph, the fractional half rounds by transferring weight between any two fractional vertices to the better endpoint of the feasible interval; the energy along that interval is concave. At most one fractional vertex remains, and discarding it when necessary gives the requested integer half of size \(\lfloor n/2\rfloor\).

The accompanying Lean file checks the algebraic identities and the deduction from the curvature estimate and the prior density inequality. The extraction of the independent neighborhood and the graph interpretation are proved above.
