# Can every Zolotarev minimizer be obtained from a polygon of rectangles?

Let $E$ be a finite union of disjoint nondegenerate compact intervals in $\mathbb R$.
Let $f$ equal $+1$ on the passbands and $-1$ on the stopbands.
We minimize $\|R-f\|_E$ over real rational functions of degree at most $n$ without poles on $E$.
Poles in the gaps are allowed.
An affine change of the output converts any other pair of distinct target levels to this normalization.

There are three different statements.

| Geometry | Result |
|---|---|
| An ordinary planar polygon, possibly with slits | False already in degree 2 on four bands (§2). |
| Overlapping sheets with one single-valued holomorphic coordinate, possibly branched | False in degree 7 on ten bands, even with arbitrary corner values (§3). |
| A disk assembled from cut rectangles, with partial edge identifications and local coordinate changes $u\mapsto\pm u+c$ preserving the tile map | True for every nonconstant real rational function (§4). |

The degree-seven example has precisely two global minimizers.
Neither admits a single-valued coordinate of the proposed kind.
The argument uses only monotonicity on the real axis and a polynomial zero count.

## 1. What a rectangle forces

Write $\mathbb H=\{z:\Im z>0\}$, $\Pi=(-1,1)+i(0,\tau)$ with $\tau>0$.
Let $S_0:\Pi\to\mathbb H$ be a conformal bijection.
Its Schwarz reflections across the sides define a meromorphic elliptic function $S:\mathbb C\to\widehat{\mathbb C}$.
For an ordinary polygon $P$ the proposed factorization is

$$
\mathbb H\xrightarrow[\text{conformal}]{\Phi}P
\xrightarrow{S|_P}\widehat{\mathbb C},
\qquad R=S\circ\Phi .
$$

In a reflected tile, the interior maps to an open half-plane.
Each open edge maps one-to-one onto an arc of $\widehat{\mathbb R}=\mathbb R\cup\{\infty\}$ between neighboring corner values.
At a vertex $u_0$ the angle $\pi/2$ maps to $\pi$, so the local degree is two.
Equivalently, two successive reflections give $S(u_0+v)=S(u_0-v)$ and exactly two sectors of angle $\pi/2$ map to each half-plane near the vertex.
At a pole the local degree is measured using $1/S$.

It follows that all critical values of $S$ are real and every preimage of a corner value is a vertex of local degree two.
Thus we have two obstructions.

* If $\Phi$ is conformal, every critical point of $R$ in $\mathbb H$ must have a real critical value.
* Even for a holomorphic map $W:\mathbb H\to\mathbb C$ with critical points and self-overlaps, $R=S\circ W$ forces every preimage in $\mathbb H$ of a corner value to have even local degree.
  This follows by multiplication of local degrees.

For the converse to the second condition for a holomorphic lift, see [the square-root criterion](polygon-lift.md).
The [paper *Chebyshev representation for rational functions*, §§8.2–8.3](https://www.inm.ras.ru/wp-content/uploads/library/Comp-Tech/BOGA11SE.pdf#page=18) discusses a slit rectangle and a two-sheeted polygon with interior branching.

### A global optimality test

Fix $0<\mu<1$, $a=1-\mu$, $b=1+\mu$, $c=ab$.
Suppose $R=P/Q$ has degree at most $n$ and error at most $\mu$.
On each of $m$ ordered bands let $R$ take the two distinct endpoints of the allowed range $f[a,b]$ at the two endpoints of the band, in either order.
Let $s$ count the changes of $f$ across the $m-1$ bounded gaps.

**Lemma.** If $2m+s>4n$, the best error is $\mu$, and the only minimizers are $R$ and $R^*=c/R$.

**Proof.**
The involution $t\mapsto c/t$ exchanges the two endpoints of each allowed range and preserves that range.
In particular, $R^*$ also attains error $\mu$.
Let $T=A/B$ be any competitor with error at most $\mu$, and take both fractions in reduced form.
Consider

$$
U=AQ-BP=BQ(T-R),\qquad
V=AP-cBQ=BP(T-R^*).
$$

Both polynomials have degree at most $2n$.
At every band endpoint $T$ lies between $R$ and $R^*$.
Thus the signs prescribed for $T-R$ and $T-R^*$ are opposite, with zero permitted.
Within one band the prescribed signs swap between its two endpoints.
The signs of $B,P,Q$ are constant and nonzero throughout that band.
Consequently the prescribed sign of each of $U,V$ changes once between the endpoints, and the product of the prescribed signs is

$$
-\mathrm{sgn}(B^2PQ)=-f .
$$

Across a gap where $f$ changes sign, exactly one of the two prescribed signs changes.
This gives at least $2m+s$ changes in total.

For a nonzero polynomial, even weakly prescribed signs at ordered points force the degree to be at least the number $k$ of prescribed changes.
Indeed, retain one point from each run of equal signs, obtaining $y_0<\cdots<y_k$.
If the degree of the polynomial $D$ were less than $k$, the leading coefficient in the Lagrange interpolation formula would give

$$
0=\sum_{i=0}^k\frac{D(y_i)}{\prod_{j\ne i}(y_i-y_j)}.
$$

All nonzero terms have the same sign.
Vanishing of all terms would give $k+1$ distinct roots, also impossible.

If $U,V$ are both nonzero, the sum of their degrees must therefore be at least $2m+s>4n$.
This contradicts the degree bounds.
The identities $U\equiv0$ and $V\equiv0$ give precisely the two claimed functions, respectively.
This proves the lemma.

## 2. A planar counterexample in degree two

Take

$$
R(z)=1/z-z,\qquad
E=\{x\in\mathbb R:1/2\le |R(x)|\le 3/2\},\qquad
f(x)=\mathrm{sgn}\,R(x).
$$

Writing $\alpha=(\sqrt{17}-1)/4$ and $\beta=(\sqrt{17}+1)/4$, the intervals are

$$
[-2,-\beta],\quad[-\alpha,-1/2],\quad[1/2,\alpha],\quad[\beta,2].
$$

Their signs are $+,-,+,-$.
On each of the two real components separated by $0$, the fraction decreases from $+\infty$ to $-\infty$.
Each band is a complete traversal of one of the two allowed ranges.
The lemma applies with $m=4$, $s=3$, $n=2$ since $11>8$.
The best error is $1/2$.

Now $R'(i)=0$ and $R(i)=-2i$.
The second minimizer $3/(4R)$ has the same critical point with value $3i/8$.
Both contradict the first obstruction in §1 for every choice of $\tau$ and $S_0$.

## 3. An obstruction even for overlapping sheets

For every $n\ge7$ take

$$
\boxed{\displaystyle
R_n(z)=z+\frac{z}{z^2+1}-\sum_{j=1}^{n-3}\frac{1}{z-j}.}
$$

There are $n-3$ simple real poles, two simple poles at $\pm i$, and one simple pole at infinity.
Hence the degree is $n$.
On the real axis away from the poles,

$$
R_n'(x)=\frac{x^4+x^2+2}{(x^2+1)^2}
+\sum_{j=1}^{n-3}\frac1{(x-j)^2}>0 .
$$

On each of the $n-2$ real components of the complement of the finite real poles, $R_n$ increases from $-\infty$ to $+\infty$.
For any finite real value there are exactly $n-2$ real preimages, all simple.
The two remaining preimages are nonreal and conjugate.
Both are simple since they have equal multiplicity and together contribute only two.
The value $\infty$ has the same property by the pole list.

In particular, **every** $t\in\widehat{\mathbb R}$ has a simple preimage in $\mathbb H$.
The second obstruction in §1 rules out even a single corner value, however the four values are chosen.

To verify global optimality, fix the following data once and for all, independently of the competitors.

$$
E_n=\{x\in\mathbb R:1/2\le |R_n(x)|\le 3/2\},\qquad
f_n(x)=\mathrm{sgn}\,R_n(x)\quad(x\in E_n).
$$

Each increasing component supplies a negative band followed by a positive band.
All bands are compact, nondegenerate and pairwise disjoint.
There are $m=2(n-2)$ bands with alternating targets, so $s=m-1$.
Thus

$$
2m+s=6n-13>4n\qquad(n\ge7).
$$

For $n=7$ the count is $29>28$.
By the lemma the only minimizers are $R_n$ and $3/(4R_n)$, with error $1/2$.
The real Möbius map $t\mapsto3/(4t)$ permutes $\widehat{\mathbb R}$ and preserves local degrees.
Both minimizers therefore fail the same test.
The construction also works for any $0<\mu<1$ by using $1-\mu$ and $1+\mu$ in the definition of the bands and replacing $3/4$ by $1-\mu^2$.

### The infimum over single-valued representations is strictly worse

Fix $n\ge7$ and the bands just constructed.
Suppose a sequence of real fractions of degree at most $n$, each admitting a single-valued lift, has errors tending to $1/2$.
Normalize each reduced pair of coefficient vectors to have joint norm one and pass to a convergent subsequence with limit $(A,B)$.
The limiting inequality on $E_n$ is

$$
|A-f_nB|\le \tfrac12|B|.
$$

If $B$ vanishes identically, then so does $A$, contradicting the normalization.
After cancellation the limit has no poles on the bands, since it is bounded there away from the finitely many possible cancellation points.
By continuity it satisfies the same bound everywhere on the bands.
It must be one of the two minimizers.
Both have degree $n$, so no cancellation or degree drop actually occurred.

Choose one corner value for each representing rectangle and take a further subsequence converging in $\widehat{\mathbb R}$.
Write these values in homogeneous coordinates $[\alpha_j:\beta_j]$ with unit representatives tending to $[\alpha:\beta]$.
The polynomial $\beta A-\alpha B$ has a simple zero in $\mathbb H$.
By continuity of simple roots, $\beta_j A_j-\alpha_j B_j$ has a simple zero there for all sufficiently large $j$.
This contradicts the second obstruction of §1, even if the rectangle and the corner values vary along the sequence.

## 4. A representation that always works

A more general construction allows a surface made from copies of the rectangle and its reflections.
We may cut tiles, glue the banks of cuts, and glue parts of edges with matching values of $S$.
The flat coordinates are local.
A transition $u\mapsto\pm u+c$ must preserve $S$.
The minus sign allows a half-turn when a coordinate is continued around an interior vertex.

**Theorem.** For every nonconstant real rational map $R$ of degree $d$ and every fixed tile map $S_0$, there is such a disk $P$ assembled from $d$ tiles, a conformal bijection $\Phi:\mathbb H\to P^\circ$, and a meromorphic function $L:P^\circ\to\widehat{\mathbb C}$ given by the reflected tile maps, with

$$
R=L\circ\Phi .
$$

**Proof.**
Work first in the two half-planes of the value variable $t$.
In the upper half-plane cut from each interior critical value of $R$ to the boundary, making the remaining open domain simply connected.
In rectangle coordinates one may use horizontal segments to the left edge, merging overlaps and marking the critical values.
In the lower half-plane take the conjugate cuts.

Over each of the two slit domains there are $d$ single-valued inverse branches of $R$, since the domains are simply connected and avoid the critical values.
Each branch lies entirely in one half-plane of the argument variable $z$, since $R$ is real on the real circle.
Conjugation pairs branches over opposite value domains.
Exactly one member of each pair lies in $\mathbb H$ of the argument variable.
Keep those $d$ branches, giving each the corresponding cut rectangular tile.

Glue banks by continuation of the inverse branches.
Mark the real critical values, the four corner values and the ends of the cuts on the real circle of values.
Along each remaining open arc a regular inverse branch either stays real or stays off the real circle.
Real preimages form boundary arcs.
A preimage in $\mathbb H$ joins the matching edge segments of two retained tiles.
At marked points use the local model $t-t_0=\zeta^e$ in suitable coordinates, where $e$ is the local degree, using reciprocal coordinates at infinity.
This fills in the vertices.

The inverse branches now give a conformal bijection $X:P^\circ\to\mathbb H$.
Indeed, each point of the original upper half-plane occurs exactly once after the matching preimages have been identified.
The tile values agree on the seams and define $L=R\circ X$.
The flat coordinates differ by periods or by a change of sign followed by a translation, as also follows from the two branches of the inverse elliptic integral.
Taking $\Phi=X^{-1}$ proves the theorem.

**Where the distinction matters.**
If $R(z_0)$ is a corner value and $R$ has local degree $e$ at $z_0\in\mathbb H$, the flat surface has $2e$ right angles there, of total angle $e\pi$.
For $e=1$ the flat coordinate centered at the vertex behaves like $\sqrt{z-z_0}$.
Continuation around the vertex changes its sign.
The tile map is even around a corner, so its value is single-valued.
For the example in §3 there is exactly one such interior vertex for each of the four corner values.

### Gluing two adjacent corners

Take the unit half-disk in the flat coordinate $u$ centered at the common vertex.
Identify $u=r$ with $u=-r$ for each $0\le r\le1$.
The two red radii become a single seam.

![Rolling the half-disk until the two red radii meet](half-turn-steps.svg)

In the disk coordinate $z=u^2$, the red seam maps to $[0,1]$ and the original shared edge inside the half-disk maps to $[-1,0]$.
The purple semicircle from $r$ to $-r$ becomes a full circle of radius $r^2$.
This explains how a cone of total angle $\pi$ has a disk as a conformal coordinate neighborhood.

![Two right angles form the cone, and squaring gives a full disk](half-turn-gluing.svg)

[Download the gluing steps (PNG)](half-turn-steps.png) · [Download the coordinate diagram (PNG)](half-turn-gluing.png)

This reconstruction uses the rational map to determine the gluings.
Finding the minimizer and its gluing pattern from prescribed band endpoints is a separate problem.
The statement excludes constant maps, which cannot be compositions of the indicated nonconstant conformal maps.

[Earlier examples and the lift criterion](polygon-lift.md) · [Restricted slit and cross-gluing construction](glued-optimality.md)
