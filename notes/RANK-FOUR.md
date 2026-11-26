# Strict interlacing in rank four with constant line size

Robert Stefanowicz · AI-assisted research note · 26 November 2026

**Theorem.** Let $M$ be a finite simple rank-four matroid. Assume that every rank-two flat contains the same number $k$ of points. The dual Chow polynomial $H^*_M$ has three simple negative roots and the dual right augmented Chow polynomial $F^*_M$ has four simple negative roots. In increasing order they alternate strictly as $F,H,F,H,F,H,F$. The sizes of rank-three flats may vary, and an abstract matroid suffices.

## The rank-four test

Let $f_S$ count chains of flats with internal rank set $S$, and write $n=f_1$ and $L=f_2$. Subscripts such as 123 denote the rank set $\{1,2,3\}$. The rank-four specialization of the flag gamma formula of Caiolo, Ferroni and Hoster gives

$$
\begin{aligned}
A&=f_{123}-f_{12}-f_{13}-f_{23}+n+L+f_3-1,\\
B&=f_{13}+f_{23}-n-L-2f_3+2,\\
E&=f_{12}-n-L+1,\qquad D=L-1.
\end{aligned}
$$

With $z=x/(1+x)^2$, the polynomials are $H^*=(1+x)^3(A+Bz)$ and $F^*=(1+x)^4(A+(B+E)z+Dz^2)$. Issue #675 used these formulas to prove interlacing for other rank-four classes. The contribution here is a determinant bound derived from equal line sizes. [Original flag formula, Theorem 4.9](https://arxiv.org/html/2605.28474v1) · [Rank-four determinant test](https://github.com/1337isnot1337/solved-conjectures/issues/675)

## Double counting

Let $h$ count the planes, that is, rank-three flats. For each plane $P$ put $t_P=|P|$, and let $T=\sum_P t_P$ and $U=\sum_P t_P(t_P-1)$. Every pair of points spans a unique line. Applied in $M$ and within each plane this gives

$$
L=\frac{n(n-1)}{k(k-1)},\qquad J=f_{23}=\frac{U}{k(k-1)}.
$$

Each point-line incidence along a given line has $k$ choices of point. Thus $f_{12}=kL$, $f_{13}=T$, and $f_{123}=kJ$. In particular

$$
\begin{aligned}
E&=(k-1)L-n+1=\frac{(n-1)(n-k)}{k},\\
A&=(k-1)J-T+h-E,\qquad B=T+J-2h-n-L+2.
\end{aligned}
$$

Using these identities and $D=L-1$, direct expansion gives

$$
\frac{k(k-1)}{n-k}(BE-AD)
= n(T-h)-U +(k-1)\big[n(T-2h-n)+h+2n-1\big].
$$

Every plane has at least three points, so $T\ge3h$. Every point belongs to at least three planes. Indeed, extend the point $p$ to a basis $\{p,a,b,c\}$. The closures of $\{p,a,b\}$, $\{p,a,c\}$ and $\{p,b,c\}$ are distinct planes. Thus $T\ge3n$. Together these inequalities give $T-2h\ge T/3\ge n$. Finally $U\le n(T-h)$ follows term by term from $t_P\le n$. Since $n>k\ge2$ and $h\ge0$, we obtain the explicit bound

$$
BE-AD\ \ge\ \frac{(n-k)(h+2n-1)}{k}\ >0.
$$

## Root order

The full flag h-number $A$ equals the absolute top Möbius number of the geometric lattice of flats, which is positive. For example, by the broken-circuit theorem it counts no-broken-circuit bases, and the lexicographically least basis contains no broken circuit. Also $D>0$ and $E>0$, so the determinant inequality implies $B>0$. At the root $z_0=-A/B<0$ of the linear gamma polynomial, the quadratic gamma polynomial equals $A(AD-BE)/B^2<0$. Its value at zero is positive and its leading coefficient is positive. It therefore has one root in each of $(-\infty,z_0)$ and $(z_0,0)$.

The map $x\mapsto x/(1+x)^2$ decreases from zero to $-\infty$ on $(-\infty,-1)$ and increases from $-\infty$ to zero on $(-1,0)$. This transfers the strict separation to the two real branches. At $x=-1$, $H^*$ has an additional simple root and $F^*(-1)=D>0$. Counting roots exhausts degrees three and four and proves the theorem.

## A matroid with unequal plane sizes

Take the 31 points of $\mathrm{PG}(4,2)$, represented by nonzero binary vectors of length five. Extend scalars to $\mathbb F_2(s)$ and project the vectors by quotienting by the span of $v=(1,s,s^2,s^3,0)$. The quotient spans dimension four. The smallest binary-defined subspace whose scalar extension contains $v$ is the four-space $W$ of vectors with last coordinate zero, since $1,s,s^2,s^3$ are linearly independent over $\mathbb F_2$. A binary subspace loses one rank on projection exactly when it contains $W$.

Thus the 155 binary lines survive with three points each. The 15 points of $W$ form a single plane, and each binary three-space not contained in $W$ gives a seven-point plane. Indeed, adding a new binary point could preserve projected rank three only if its binary span with the three-space were $W$. Every quotient plane has a spanning triple, and these two cases exhaust its closure. There are 140 seven-point planes and one fifteen-point plane. This example has three-point circuits and unequal plane sizes. Exact enumeration gives $A=896$, $B=1544$, $E=280$, $D=154$, $BE-AD=294336$. Run `python3 check_equal_lines.py` to reproduce the counts.

The example also lies outside the all-sizes general-position-complement extension in [issue 675](https://github.com/1337isnot1337/solved-conjectures/issues/675). Every plane has at most 15 points, leaving at least 16 exterior points. Among their at least 120 unordered pairs, two pairs have the same nonzero sum in the original binary 5-space, which has just 31 nonzero vectors. The pairs are disjoint and the four vectors remain dependent after projection.

## Verification and scope

`RankFourEqualLines.positive_determinant` checks the displayed algebraic identity and the strict inequality from the stated aggregate incidence bounds. Lean 4.35.0 compiled the source with warnings as errors and the stock checker replayed it. Its axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`. The matroid counting argument and the final root-order argument are given above as a mathematical proof. The package contains a formal Lean proof of the determinant step. The general rank-four case with variable line sizes and the priority of this equal-line-size theorem remain open in this note. For $k=2$, rank-four paving matroids are already covered by the independent paving theorem in the project's [research branch](https://github.com/1337isnot1337/solved-conjectures/tree/research/research/caiolo-ferroni-hoster-paving).
