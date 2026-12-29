# A sharp bound for independent domination when removing the maximum-degree vertices leaves independence number two

**Abstract.** Let \(M\) be the set of all vertices of maximum degree in a finite simple graph \(G\) of order \(n\). Suppose \(M\) is independent and \(\alpha(G-M)=2\). We prove that the independent domination number satisfies
\[
 i(G)\le 2+\frac{3n}{128}.
\]
The positive orders admitting equality are precisely the multiples of 384, even if the examples must be connected. We also show that the first order at which \(i(G)\) can exceed two is 45. The proof counts how often subsets of a triangle-free complement cover its edges. Restricting that count to a neighborhood rules out the last smaller candidate.

## 1. The question and earlier examples

An independent dominating set is an independent set \(S\) such that every vertex outside \(S\) has a neighbor in \(S\). This is equivalent to maximality of \(S\) under inclusion. Write \(i(G)\) for the minimum size of such a set and \(\alpha(G)\) for the maximum size of an independent set.

[Written on the Wall II, Conjecture 422a](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json), dated 8 December 2010, proposed
\[
 i(G)\le \alpha(G-M)+2\left\lfloor |E(G[M])|/3\right\rfloor
\]
for connected graphs of order greater than three. Related conjectures appear in [DeLaViña, Pepper and Waller, *Graffiti.pc on the Independent-Domination Number of a Graph*, Conjectures 2.3 and 2.4](https://www.uhd.edu/documents/academics/sciences/dpw-cn2011.pdf). Under our two hypotheses the proposed bound becomes \(i(G)\le2\). Earlier constructions have already disproved it.

* [Akmal Bakhodirov’s Fano-plane construction](https://github.com/S0ME2/wow422a/blob/7757cdf563dd96ba34f3cbaffd59bd8ad02d262c/paper/wow422a.tex) uses seven independent points and two cliques with no edges between them. Each clique has four vertices per Fano line, each adjacent to the points off its line. The resulting 63-vertex graph has \(i(G)=3\). Replacing four by any \(k\ge4\) gives order \(14k+7\) with the same minimum. The [registered Lean result, version 1](https://data.palomar-registry.org/entries/PALOMAR-2026-12-03-000106-v1.json), covers the 63-vertex instance.
* The [AI Village construction for 422a](https://gitlab.com/ai-village-agents/village/graffiti-verification/-/blob/b62664f7ebfa12f180e7f9dce9844726c4849aad/verify/verify_conj422a.py) already gives \(n=45\lambda\) and \(i(G)=2+\lambda\) for every integer \(\lambda\ge1\). A [separate Lean proof of the 45-vertex instance](https://github.com/vjdad4m/maths/blob/9c96d9253578281f393288e15a6f2e0dbb90e234/graffiti-422a/Proof422a.lean) credits Claude Opus 5 at AI Village. We describe the family in Section 5.

These examples motivate two extremal questions. How large can \((i(G)-2)/n\) be, and when can it first be positive? The AI Village family attains \(1/45\), already establishing linear growth. The sharp value below exceeds that ratio by \(7/5760\). We make no claim of priority for the disproof, the previous examples, or the extremal results.

**Theorem.** Suppose \(M\) is independent and \(\alpha(G-M)=2\).

1. Every such graph satisfies \(128i(G)\le256+3n\).
2. For each positive integer \(n\), there exists a connected graph in this class of order \(n\) satisfying \(128i(G)=256+3n\) if and only if \(384\mid n\).
3. If \(n\le44\), then \(i(G)\le2\). There is a connected example of order 45 with \(i(G)=3\). Every example of that order with \(i(G)\ge3\) has \(|M|=9\) and maximum degree 24.

The upper bounds require no connectivity. Part 2 concerns equality before rounding and asserts existence at the specified orders. Part 3 concerns only this graph class. For example, a [26-vertex counterexample to 422a](https://github.com/levzzz5154/open-problems-lean/blob/5fac952e5ea3aebe76ece3fc5f32999e99a34d87/Graffiti422a.lean) has independence number four after deleting \(M\).

## 2. Counting covered edges

Put \(B=V(G)\setminus M\), \(b=|B|\), \(m=|M|\), \(\Delta=\Delta(G)\), and \(c=b-\Delta\). The independent pair in \(B\) ensures \(b\ge2\), and a maximum-degree vertex exists, so \(m\ge1\). Independence of \(M\) gives \(0\le c\le b\). The complement \(F=\overline{G[B]}\) contains an edge and no triangle.

For \(p\in M\), let \(C_p=B\setminus N_G(p)\). Each \(C_p\) has size \(c\). For \(z\in B\) write \(A_z=M\setminus N_G(z)\) and \(k_z=|A_z|\). Counting nonadjacencies between the two sets gives \(\sum_{z\in B}k_z=mc\).

Because \(M\) includes every vertex of degree \(\Delta\), each \(z\in B\) satisfies
\[
 b-1-d_F(z)+m-k_z=d_G(z)\le\Delta-1=b-c-1.
\]
Thus \(d_F(z)+k_z\ge c+m\). Summing and writing \(D=2|E(F)|\) gives
\[
 L:=bc+m(b-c)=mb+(b-m)c\le D\le 2\lfloor b^2/4\rfloor. \tag{1}
\]
For the upper bound, in any nonempty triangle-free graph on \(v\) vertices take the neighborhood \(X\) of a vertex of maximum degree \(s\). Since \(X\) is independent, every edge meets its complement, giving at most \(s(v-s)\le v^2/4\) edges. The same bound holds for the empty graph.

For every edge \(xy\) of \(F\), the two vertices are independent in \(G\) and dominate \(B\). Otherwise a third vertex of \(B\) would form an independent triple with them. Consequently
\[
 \{x,y\}\cup(A_x\cap A_y)
\]
is an independent dominating set of \(G\). In particular, if \(i(G)\ge2+q\) for an integer \(q\ge0\), each edge of \(F\) belongs to at least \(q\) of the induced graphs \(F[C_p]\). Applying the triangle-free bound separately to each gives
\[
 qL\le qD\le 2\sum_{p\in M}|E(F[C_p])|
 \le 2m\lfloor c^2/4\rfloor. \tag{2}
\]

## 3. Optimization and equality orders

If \(i(G)\le2\), the upper bound is immediate and strict. This includes the possibility \(i(G)=1\), realized by the three-vertex path. Otherwise put \(q=i(G)-2\ge1\).

From \(L=b^2-(b-m)\Delta\le b^2/2\) we obtain \(b>m\). Substituting the second expression for \(L\) in (1) gives
\[
 0\le c\le c_0:=\frac{b(b-2m)}{2(b-m)},\qquad b\ge2m.
\]
For \(u\ge0\), \(u^2/(mb+(b-m)u)\) is nondecreasing, as is seen by cross multiplication. Since \(L>0\), (2) therefore gives
\[
 q\le \frac{mc^2}{2L}
 \le\frac{m(b-2m)^2}{4(b-m)^2}. \tag{3}
\]
Evaluating the difference from the desired bound yields
\[
 3n-128q
 \ge 3(b+m)-\frac{32m(b-2m)^2}{(b-m)^2}
 =\frac{(b-5m)^2(3b-5m)}{(b-m)^2}\ge0. \tag{4}
\]
Here \(3b-5m\ge m>0\). This proves Part 1. Equality forces \(b=5m\), so \(n=6m\). Also \(128q=3n\) forces \(128\mid n\). Together these divisibilities give \(384\mid n\).

To realize equality let \(t\ge1\) be an integer. Take an independent set of \(64t\) vertices, arranged in an \(8\times8\) grid of cells with \(t\) vertices per cell. Add two cliques \(X,Y\), each of order \(160t\), with no edges between them. Each clique has eight labels in \(\mathbb Z/8\mathbb Z\) with \(20t\) vertices per label. An \(X\)-vertex of label \(a\) is adjacent to every grid vertex except those in rows \(i\) for which \(i+a\in\{0,1,2\}\) modulo eight. Use the same rule on columns for \(Y\).

A grid vertex sees five labels in each clique and has degree \(200t\). A clique vertex sees \(40t\) grid vertices and has degree \(200t-1\). The grid is exactly the maximum-degree set. Every grid vertex meets both cliques, giving connectivity, and the two cliques induce a graph of independence number two.

An independent dominating set meeting both cliques takes one vertex from each. The common nonneighbors in the grid form nine cells, so all \(9t\) of their vertices are forced. These vertices together with the pair suffice. A set meeting only one clique must include at least \(24t\) grid vertices as well as the clique vertex. A set meeting neither must contain all \(64t\) grid vertices. Thus \(i(G)=9t+2\) and \(n=384t\). This proves Part 2. As \(t\) is unbounded, no smaller linear coefficient can hold even with an arbitrary fixed additive constant.

## 4. The first possible order above two

A local count strengthens (2) in small orders. Let \(s=\Delta(F)\) and take \(X\) to be a neighborhood of size \(s\) in \(F\). It is independent in \(F\). We have \(bs\ge D\ge L\). Put \(a_p=|C_p\cap X|\). Each edge incident with \(X\) crosses the cut from \(X\) to \(B\setminus X\), and \(F[C_p]\) contains at most \(a_p(c-a_p)\) such edges. Also \(\sum_{z\in X}k_z=\sum_p a_p\). Whenever \(i(G)\ge2+q\),
\[
\begin{aligned}
 q(c+m)s
 &\le q\sum_{z\in X}\bigl(d_F(z)+k_z\bigr)\\
 &\le \sum_{p\in M}\bigl(a_p(c-a_p)+qa_p\bigr)\\
 &\le m\left\lfloor\frac{(c+q)^2}{4}\right\rfloor. \tag{5}
\end{aligned}
\]
The degree sum here counts each edge of the cut once.

Suppose \(n\le45\) and \(i(G)\ge3\). By Part 1, \(43\le n\le45\). Take \(q=1\) in the necessary inequalities. Since \(b=n-m\ge2m\), (3) implies
\[
 m(n-3m)^2\ge4(n-2m)^2,\qquad 1\le m\le n/3. \tag{6}
\]
Here is a short reduction of the integer check. For fixed \(m\), the ratio \((n-3m)/(n-2m)=1-m/(n-2m)\) is nonnegative and increasing on \(n\ge3m\). At \(n=45\), the difference of the sides of (6) factors as
\[
 (m-9)(9m^2-205m+900).
\]
For \(1\le m\le5\) the quadratic is positive, and for \(6\le m\le15\) it is negative. Thus only \(6,7,8,9\) need checking. Substitution in (6) leaves the seven rows below.

Write \(u=\lfloor c_0\rfloor\) and \(R(z)=mz^2-2(mb+(b-m)z)\). By (2) we need \(R(c)\ge0\) and \(0\le c\le u\). The monotonicity used in (3) shows that if \(R(z)<0\) at a nonnegative \(z\), the same holds at every smaller nonnegative argument.

| \(n\) | \(m\) | \(b\) | \(u\) | \(R(u-1)\) | \(R(u)\) |
|---:|---:|---:|---:|---:|---:|
| 43 | 7 | 36 | 13 | −192 | −75 |
| 44 | 7 | 37 | 14 | −115 | 14 |
| 44 | 8 | 36 | 12 | −224 | −96 |
| 45 | 6 | 39 | 15 | −216 | −108 |
| 45 | 7 | 38 | 14 | −155 | −28 |
| 45 | 8 | 37 | 13 | −136 | 6 |
| 45 | 9 | 36 | 12 | −153 | 0 |

Thus \(c=u\) in any surviving row. For \((m,b,c)=(7,37,14)\) or \((8,37,13)\), \(L\) is 679 or 673 respectively. Both force \(s\ge19\). Inequality (5) requires \(4s(c+m)\le m(c+1)^2\). Its left side is at least \(4\cdot19\cdot21=1596\), while the right side is 1575 or 1568. Both rows fail.

The only remaining parameters are \(m=9,\ b=36,\ c=12\). Then \(n=45\), \(\Delta=24\), and (1) forces \(D=648\), or 324 unordered complement edges. This proves the exclusion through order 44 and the numerical assertions at order 45.

## 5. Attainment at order 45

For completeness, consider the [AI Village family](https://gitlab.com/ai-village-agents/village/graffiti-verification/-/blob/b62664f7ebfa12f180e7f9dce9844726c4849aad/verify/verify_conj422a.py) from Section 1. For a positive integer \(\lambda\), take an independent \(3\times3\) grid with \(\lambda\) vertices per cell. Add two cliques of size \(18\lambda\) with no edges between them. In the first clique each vertex omits one whole row and is adjacent to every other grid vertex, with \(6\lambda\) copies of each choice. In the second clique use columns instead.

A grid vertex has degree \(24\lambda\), and a clique vertex has degree \(18\lambda-1+6\lambda=24\lambda-1\). Each grid vertex sees both cliques, so the graph is connected. Removing its maximum-degree vertices leaves independence number two. A cross pair of clique vertices together with their common omitted cell is an independent dominating set of size \(2+\lambda\). Every independent dominating set meeting both cliques must contain at least this many vertices. Meeting just one clique requires at least \(1+3\lambda\) vertices, and meeting neither requires \(9\lambda\). Hence \(n=45\lambda\) and \(i(G)=2+\lambda\).

At \(\lambda=1\) this gives a connected graph of order 45 with independent domination number three. Together with Section 4 this proves Part 3. The 45-vertex graph attains the first order threshold. Equality in the rational bound of Part 1 begins at order 384.

## 6. Formal verification

The accompanying Lean 4.37.1 formalization represents a finite graph by a symmetric irreflexive relation on a type equipped with a duplicate-free list covering all its vertices. The maximum-degree set is defined by comparison with the degree of every vertex. The independence-number assumption requires an independent pair outside that set and excludes an independent triple there.

The declarations below are in the namespace `MaxInd`.

| Mathematical assertion | Lean declarations |
|---|---|
| Universal upper bound | `independentDomination` |
| Connected attaining family and equality orders | `sharpFamily`, `equalityOrders` |
| Lower threshold, upper bound through order 44 and forced parameters at 45 | `minimum45`, `smallMaximal`, `parameters45` |
| Connected 45-vertex example with minimum three | `fortyFiveWitness` |

The formal proof counts edges in both orientations, uses a polynomial identity in place of the divisions in (3)–(4), and checks the integer endpoints for the three possible orders and 15 possible values of \(m\). It checks the 45-vertex instance of the earlier family. The general \(\lambda\) calculation in Section 5 is included for context. The local Lean replay reports only `propext`, `Classical.choice` and `Quot.sound` for the seven declarations. Machine checking addresses the stated mathematical claims. Priority and human peer review are separate questions.

### Comparison interface

The seven declarations above explain the internal proof. Six theorem names are compared in the independent Challenge and Solution modules.

| Compared theorem | Proof in Solution |
|---|---|
| MaxInd.upperBound | independentDomination |
| MaxInd.attainment | sharpFamily |
| MaxInd.exactOrders | equalityOrders |
| MaxInd.belowFortyFive | smallMaximal |
| MaxInd.firstExample | fortyFiveWitness |
| MaxInd.atFortyFive | projection of parameters45 |

The 384t and 45 constructions share a grid argument. The former uses cyclic sets of three labels in each direction, and the latter uses one label. For the 45 example, a finite enumeration implements the three-by-three construction in Section 5. The six claims do not include any result about orders 46 and above other than the global bound, its sharpness and the equality orders.
