# A slope bound without quadratic growth

[Lean theorem](../BlochApprox/ND/MassGap.lean) · [Counterexample](../BlochApprox/ND/Counterexample.lean) · [Band application](guide.md) · [中文说明](overview-zh.md#平移曲率与二次增长)

A smooth objective can lose at least order $L^{-2}$ on all sources of slope at most $L$, even when its deficit is quartic in the distance to the full set of maximizers along a family of sources. Both assertions hold for the same objective below.

## Weak derivatives and prescribed mass

On the unit torus let $H>0$ and take a closed set $P\subseteq\mathbb R$ meeting $[0,H]$. Consider measurable sources and their fields

$$
\mathcal B_P=\left\lbrace f\mid 0\le f\le H,\quad\int f\in P\right\rbrace,
\qquad K_P=\left\lbrace G\ast f\mid f\in\mathcal B_P\right\rbrace.
$$

Let $G\in W^{1,1}(\mathbb T^d,\mathbb R)$. Each field has a continuous representative with continuous coordinate derivatives. Assume $J$ is continuous on $K_P$ and has a twice continuously Fréchet differentiable extension in the uniform norm near each maximizer. At each maximizer $v$ assume there is a coordinate $i$ such that

$$
J''(v)[\partial_i v,\partial_i v]>0.
$$

[`maximum_gap`](../BlochApprox/ND/MassGap.lean) proves that the maximum is attained and there exists $a>0$ such that

$$
\max_{K_P}J-J(G\ast f)\ge\frac{a}{(1+L)^2}
$$

for every $L\ge0$ and every $f\in\mathcal B_P$ with coordinate Lipschitz constants at most $L$. The direction can depend on the maximizer. The constant can depend on $P$. Taking $P=\mathbb R$ or $P=\lbrace\mu\rbrace$ gives `translation_gap_w11` or `translation_gap_fixed_mass`. The curvature condition is relative to the maxima for the chosen mass constraint. The spectral application in this repository still uses its original kernel assumptions.

**Weak derivatives.** [`W11`](../BlochApprox/ND/WeakKernel.lean) uses $L^1$ classes $G,D_i$ and tests the identity $\int G\partial_i\phi=-\int D_i\phi$ against continuous periodic functions with continuous partial derivative in coordinate $i$. [`w11_of_smooth`](../BlochApprox/ND/MassGap.lean) embeds the earlier smooth kernels. For translation $\tau_s$ in that coordinate, test with $\int_0^s\tau_{-r}\phi\thinspace\mathrm{d}r$ for arbitrary continuous $\phi$. [Separation by continuous tests](../BlochApprox/ND/Lone.lean) gives the equality in $L^1$

$$
\tau_sG-G=\int_0^s\tau_rD_i\thinspace\mathrm{d}r .
$$

Continuity of translations gives the norm derivative. [`raw_apply` and `raw_smooth`](../BlochApprox/ND/RoughField.lean) identify the convolution and its derivatives. Weak-star compactness of bounded sources and compactness of the translates of an integrable kernel give compact field images.

**Two feasible changes.** Clip the source to $[\eta,H-\eta]$ to get $g$. For $s=\delta/(1+L)$ with $0<\delta\le\eta/2$, put $u=\tau_sg-g$. Then $|u|\le\eta/2$ and $u$ vanishes where $f$ is within $\eta/2$ of either endpoint. Both $f+u$ and $f-u$ are feasible since $\int u=0$. The [field direction](../BlochApprox/ND/MassMoves.lean) satisfies

$$
\left\lVert G\ast u/s-D_i\ast f\right\rVert_\infty
\le H\left\lVert(\tau_sG-G)/s-D_i\right\rVert_1+\eta\lVert D_i\rVert_1.
$$

Choose $\eta$ and then $\delta$ sufficiently small. Near a maximizer, the central second difference in the chosen direction is at least a positive constant times $s^2$. [Compactness](../BlochApprox/ND/Curvature.lean) gives a uniform bound. The comparison sources may have larger slope than the starting source.

## A quartic deficit on the circle

Take $H=1$ with unrestricted mass and $G(x)=1+\alpha\cos(2\pi x)$, $0<|\alpha|<1$. Given $v=G\ast f$, write $m=\int v=\int f$ and $b=2\widehat v(1)/\alpha=\widehat f(1)$. Set

$$
J(v)=|b|^2-\left(\frac{\sin(\pi m)}{\pi}\right)^2-(m-1/2)^4.
$$

The [two real coordinates](../BlochApprox/ND/HarmonicRead.lean) of the first harmonic use cosine and sine. [`invariant`](../BlochApprox/ND/QuarticScore.lean) proves translation invariance on the entire space of continuous fields.

For a fixed mass rotate the first harmonic onto the real axis. The [centered arc](../BlochApprox/ND/Arc.lean) $f_m=\mathbf1_{[-m/2,m/2]}$ maximizes the cosine moment, by integrating

$$
(f_m-f)(\cos(2\pi x)-\cos(\pi m))\ge 0.
$$

Thus [`moment_bound`](../BlochApprox/ND/Moment.lean) gives $|b|\le\sin(\pi m)/\pi$ with equality for the centered arc. The maximum is zero, attained at $f_{1/2}$. Every maximizer has $m=1/2$ and $|b|=1/\pi$. The mean of $v'$ vanishes and differentiation multiplies its first harmonic by $2\pi i$. The [Hessian along the straight tangent](../BlochApprox/ND/QuarticScore.lean) is therefore

$$
J''(v)[v',v']=8\pi^2|b|^2=8.
$$

Write $\mathcal M$ for **all** maximizing sources and $\mathcal V$ for their fields. For $f=f_{1/2+\delta}$, $0<\delta\le1/2$, [`quartic_family`](../BlochApprox/ND/QuarticDistance.lean) proves

$$
-J(G\ast f)=\delta^4,\qquad d_1(f,\mathcal M)=\delta,
\qquad \delta\le d_\infty(G\ast f,\mathcal V)\le\delta\lVert G\rVert_\infty .
$$

The mass difference supplies both lower bounds. The concentric half-circle supplies the matching source distance. No uniqueness theorem is required.

Even [smooth competitors](../BlochApprox/ND/SmoothArcs.lean) violate both estimates. For every $c,r>0$, [`smooth_failure`](../BlochApprox/ND/Counterexample.lean) finds a single smooth periodic $f$ within $r$ of the half-circle in source distance and within $r$ of its field in uniform norm, with

$$
0<-J(G\ast f)<c\min\bigl(d_1(f,\mathcal M)^2,d_\infty(G\ast f,\mathcal V)^2\bigr).
$$

The example concerns the unrestricted mass problem. The varying-mass family gives no counterexample on a single mass slice. The growth estimates studied by [Casas, Wachsmuth and Wachsmuth, Theorems 2.3–2.4](https://arxiv.org/pdf/1707.06880#page=4) and [Mazari and Ruiz-Balet, Theorem I](https://arxiv.org/pdf/2010.10798#page=7) have their own hypotheses. The example shows why the translation-tangent hypothesis alone does not imply such growth.
