# Proof of the sharp rate

Use the [notation of the theorem](../README.md). Write $g_j=\exp(-\sigma^2\lVert Bj\rVert^2/2)$, let $G$ be the periodic kernel with these Fourier coefficients, and denote the lowest eigenvalue by $E_U(k)$. The two sides of the estimate use different features of the problem. A positive kernel gives the upper bound for every ordered eigenvalue. The lower bound uses two averages of $E_U$ to separate one fixed profile from every polynomial class.

## The spectral metric

On a plane wave of frequency $Bj$ the [covariant Laplacian](../BlochApprox/FourierDifferential.lean) $c(-i\nabla+k)^2$ acts by multiplication by $c\lVert Bj+k\rVert^2$. The [operator domain](../BlochApprox/BlochSobolev.lean) in Fourier coordinates is periodic $H^2$, characterized by $(\lVert Bj\rVert^2\psi_j)_j\in\ell^2$ for $\psi\in\ell^2$. It is independent of $k$ and the bounded potential.

The kinetic energy is diagonal in the Fourier basis, with entries tending to infinity. Multiplication by the real continuous function $G\ast U$ is a bounded self-adjoint perturbation. The [compact resolvent](../BlochApprox/BlochResolvent.lean), [ordered spectrum](../BlochApprox/BlochSpectrum.lean) and [variational estimates](../BlochApprox/BlochVariational.lean) give, for every index $i$ and every $k$,

$$
\big|\lambda_i(H_U(k))-\lambda_i(H_W(k))\big|
\le \lVert G\ast (U-W)\rVert_\infty.
$$

This estimate survives crossings. The weights $g_j$ are summable, so on the bounded ball the map $U\mapsto G\ast U$ is continuous from the weak-star topology to the uniform norm. Indeed, finitely many Fourier coefficients vary continuously and the tails are uniformly small. The ball is weak-star compact and the Fourier constraints are weak-star closed. Hence both spectral images are compact and all the distances below are attained.

Let $D_p(T)$ and $D(T)$ be the distances from $T$ to $\mathcal S_{N,p}$ and $\mathcal S_N$, respectively. By inclusion and the triangle inequality,

$$
d_{H,N}(\mathcal S_N,\mathcal S_{N,p})
=\sup_{V\in\mathcal U}D_p(F_N(V))
=\sup_T \big(D_p(T)-D(T)\big).
$$

For the last equality, compare $T$ first with a nearest point of $\mathcal S_N$ and then with the smaller set. The reverse inequality follows by taking $T$ in $\mathcal S_N$. The Lean proofs use [the Hilbert space with RMS normalization](../BlochApprox/ProfileDistance.lean) and [the two distance functions](../BlochApprox/TargetEquivalence.lean).

## Upper bound by a positive kernel

Set $\theta=\pi/(p+2)$, $b_j=\sin((j+1)\theta)$ for $0\le j\le p$, and $b_j=0$ otherwise. The positive trigonometric kernel

$$
K_p(x)=\frac{\left|\sum_{j=0}^p b_j e^{2\pi i j x}\right|^2}
{\sum_{j=0}^p b_j^2}
$$

has integral one. Its multipliers $q_h=\sum_j b_j b_{j+h}/\sum_j b_j^2$ lie in $[0,1]$ and $q_1=\cos\theta$ by the sine recurrence. The coefficient construction is classical. See [Weiße et al., *The Kernel Polynomial Method*, equations (66)–(69)](https://arxiv.org/pdf/cond-mat/0504627#page=8).

For $|z|=1$ one has $|z^h-1|\le |h||z-1|$. Square and integrate against $K_p$ to obtain $1-q_h\le h^2(1-\cos\theta)$. The product kernel on the torus sends $U$ to $U_p=(K_p\otimes K_p)\ast U\in\mathcal U_p$, preserving the uniform bound. Moreover,

$$
0\le 1-q_{j_1}q_{j_2}\le \frac{\pi^2\lVert j\rVert^2}{2(p+2)^2}.
$$

Cauchy–Schwarz on the Fourier series and Parseval give

$$
\lVert G\ast (U-U_p)\rVert_\infty
\le \frac{\pi^2 M}{2(p+2)^2}
\left(\sum_j g_j^2\lVert j\rVert^4\right)^{1/2}.
$$

The eigenvalue estimate gives the same bound in the normalized profile metric, independently of $N$. See [SineKernel](../BlochApprox/SineKernel.lean) and [QuadraticBound](../BlochApprox/QuadraticBound.lean). Sharpness requires a comparison with all of $\mathcal U_p$, including polynomials with different means, phases and mixed frequencies.

## Two regions in quasi-momentum space

Choose any shortest nonzero vector $v=Bn$ and put $L=\lVert v\rVert$. For $j\ne0$ define the free energy difference and its scaled reciprocal by

$$
\kappa_j(k)=c\big(\lVert Bj+k\rVert^2-\lVert k\rVert^2\big),
\qquad r_j(k)=d/\kappa_j(k).
$$

For any $0<b\le1/32$ choose $d>0$ sufficiently small. There are two positive-measure regions in the zone.

* In $A=\lbrace k\mid \lVert k\rVert<L/4\rbrace$ every $r_j$ lies in $(0,b]$.
* In $S$ impose $\lVert k\rVert<L/2$, $\lVert k+v/2\rVert<L/8$ and $d<\kappa_n(k)<2d$. Then $1/2<r_n<1$, while $0<r_j\le b$ for $j\ne 0,n$.

For $j\ne0,n$ the identity

$$
\lVert Bj-v/2\rVert^2
=\tfrac12\big(\lVert Bj\rVert^2+\lVert B(j-n)\rVert^2\big)-L^2/4
\ge 3L^2/4
$$

keeps the other modes separated near $-v/2$. Moving slightly from $-v/2$ toward zero places an interior point in $S$. The [geometric construction](../BlochApprox/BraggBalls.lean) works even if several vectors share the shortest length. Both regions are fixed before $p$ is chosen.

## Exact response of the lowest eigenvalue

Measure the deficit from the constant function $M$ in units of $d$ by setting

$$
m=\frac{1}{d}\int (M-U),\qquad
X_j=\frac{g_j}{d}\widehat{(M-U)}(j),\qquad
L_U(k)=\frac{c\lVert k\rVert^2+M-E_U(k)}{d}.
$$

The constant trial function and a uniform bound on the perturbation give $m\le L_U(k)\le\lVert X\rVert_{\ell^1}\le\Lambda m$ throughout the zone. Choose $\Lambda$ to dominate $1$, $\sum_j g_j$ and $2\pi\sum_j (|j_1|+|j_2|)g_j$. These sums are finite.

Assume $\lVert X\rVert_{\ell^1}\le b$ and $k\in A\cup S$. A ground eigenvector $\psi$ obeys

$$
(\kappa_j/d+L_U)\psi_j=(X\ast \psi)_j,\qquad \kappa_0=0.
$$

Every nonzero mode has $|\psi_j|\le b\lVert\psi\rVert_\infty$, so $\psi_0\ne0$. Normalize $\psi_0=1$ and put $w=\psi-\delta_0$. The [exact equations](../BlochApprox/GroundLoss.lean) are

$$
L_U=m+(X\ast w)_0,\qquad
w_j=r_j\big(X_j+(X\ast w)_j-L_Uw_j\big)\quad (j\ne0).
$$

All convolutions here run over $\mathbb Z^2$. The [response estimate](../BlochApprox/ResponseCore.lean) gives

$$
\left|L_U-m-r_n |X_n|^2\right|\le 7b^3.
$$

Now suppose two more admissible functions give $X\pm H$, each of norm at most $b$, with $H_0=0$ and $\lVert H\rVert_{\ell^1}\le bs$. Write $L_\pm$ for their scaled losses and $\Delta L=L_++L_--2L_U$. Subtracting the exact equations and then adding the two increments gives

$$
|L_\pm-L_U|\le22b^2s,\qquad
\left|\Delta L-2r_n |H_n|^2\right|\le126b^3s^2.
$$

In [ResponseJump](../BlochApprox/ResponseJump.lean) the vector storing $L_U$ at index zero and $w$ elsewhere has first differences bounded by $4bs$ and symmetric second difference bounded by $80b^2s^2$ in sup norm. Substitution into the zero-mode equation yields the displayed bounds. Keeping the factor $s^2$ in the remainder is essential because $s$ will shrink like $1/(p+1)$.

## One profile for all cutoffs

Let $A_U$ and $S_U$ be the averages of $L_U$ over $A$ and $S$. Select $t>0$ small enough that, for $b=4\Lambda t$ and $z=g_nt/8$,

$$
b\le 1/32,\qquad
[300+4\Lambda(256+16000\Lambda)]b^3\le z^2/2.
$$

Such a choice exists since $g_n>0$ and the left side of the second inequality is cubic in $t$. Choose the regions with $d\le\min(M/t,\varepsilon/(4t))$. Define the functional

$$
J(U)=t(S_U-A_U)-4\Lambda(A_U-t)^2.
$$

The averages are bounded affine functionals of the first profile component on the spectral image. Cauchy–Schwarz on each positive-measure region therefore gives a constant $C_J>0$ with

$$
|J(U)-J(W)|\le C_J\lVert F_1(U)-F_1(W)\rVert_1.
$$

Here $\lVert\cdot\rVert_1$ is the one-band RMS norm. By [compactness](../BlochApprox/ScoreMaximum.lean) there is a maximizer $V$ over $\mathcal U$.

The [cosine test function](../BlochApprox/CosineTest.lean) with $M-U=dt(1+\cos(2\pi n\cdot x))$ has $m=t$ and $|X_n|=4z$. On $A$ the response estimate gives $|A_U-m|\le8b^3$. On $S$ it gives

$$
\tfrac12 |X_n|^2-7b^3\le S_U-m\le |X_n|^2+7b^3.
$$

The test function thus yields $J(V)\ge4tz^2$. In turn, any $U$ with $J(U)\ge2tz^2$ satisfies $m\le A_U\le2t$, since $S_U\le\Lambda m$ and the quadratic penalty dominates for larger $A_U$. This puts $\lVert X\rVert_{\ell^1}$ below $b$. Applying the two average estimates then gives $|X_n|\ge z$. The [scalar estimates](../BlochApprox/ResponseScore.lean) apply to $V$ as well, so $0<\int(M-V)\le2dt<\varepsilon$.

## Separating every polynomial

Fix any $p\ge0$ and $U\in\mathcal U_p$. If $J(U)<2tz^2$ then $J(V)-J(U)\ge2tz^2$. Otherwise $|X_n|\ge z$. Choose an axis $i$ for which $n_i\ne0$. Using the [continuous representative](../BlochApprox/CutoffPolynomial.lean) and a [Bernstein estimate](../BlochApprox/CutoffBernstein.lean), we have

$$
|U(x+se_i)-U(x)|\le4\pi M(p+1)|s|.
$$

Put $\eta=\min(M,zd/(4g_n))$ and choose a fixed $\ell>0$ with $4\pi M\ell\le\eta/2$ and $|n_i|\ell\le1/2$. Set $s=\ell/(p+1)$ and form

$$
Y(x)=\max(0,\min(M-U(x)-\eta,2M-2\eta)),\qquad
h(x)=Y(x+se_i)-Y(x).
$$

Where $U$ is within $\eta/2$ of either endpoint, the clipping keeps $Y$ unchanged under the shift. Elsewhere $|h|\le\eta/2$ fits within the remaining amplitude. Thus $|h|\le M-|U|$ and $\int h=0$. Both $U+h$ and $U-h$ lie in $\mathcal U$. They serve only to compare $J(U)$ with the global maximum, so no degree condition on them is needed.

Since $0\le(M-U)-Y\le2\eta$, the selected Fourier coefficient of $Y$ retains at least half the required size. Translation multiplies each coefficient of $Y$ by a phase. The chord estimates and $0\le Y\le M-U$ give the following bounds on the two new fields $X\pm H$,

$$
H_0=0,\qquad |H_n|\ge zs,\qquad \lVert H\rVert_{\ell^1}\le\Lambda ms.
$$

The mass $m$ is unchanged, hence both new fields have norm at most $b$. See [SlackShift](../BlochApprox/SlackShift.lean) and [SlackPerturb](../BlochApprox/SlackPerturb.lean).

Averaging the symmetric response estimate gives $|\Delta A|\le128b^3s^2$ and $\Delta S\ge |H_n|^2-126b^3s^2$. For the penalty use the exact identity

$$
\Delta[(A_U-t)^2]=2(A_U-t)\Delta A+(A_+-A_U)^2+(A_--A_U)^2.
$$

The bounds $|A_\pm-A_U|\le22b^2s$ and the choice of $t$ give $\Delta J\ge tz^2s^2/2$. At least one of the two perturbations therefore increases $J$ by $tz^2s^2/4$ or more. See [ResponseGain](../BlochApprox/ResponseGain.lean).

## From the score to the distance

The two cases and the [Lipschitz bound](../BlochApprox/ScoreLipschitz.lean) imply

$$
\lVert F_1(V)-F_1(U)\rVert_1
\ge \frac{J(V)-J(U)}{C_J}
\ge \frac{\min(2tz^2,tz^2\ell^2/4)}{C_J(p+1)^2}.
$$

The same $V$ works for every $U$ and $p$. Taking the infimum over $\mathcal U_p$ preserves the estimate. Keeping the first term in the sum of squares for $N$ components costs only a factor $1/\sqrt N$. This proves the [lower bound](../BlochApprox/GeneralObstruction.lean) and the [two-sided estimate](../BlochApprox/GeneralSharpness.lean).

Finally the mean of $c\lVert k\rVert^2+M-E_V(k)$ over the whole zone lies between $\int(M-V)$ and $\Lambda\int(M-V)$. It is positive and can be made arbitrarily small by choosing $\varepsilon$. A finite set of positive means would have a positive minimum. Thus [infinitely many distinct profiles](../BlochApprox/SharpTargets.lean) achieve the sharp order for each fixed $N$.

The lower constant can depend strongly on the parameters. The estimate concerns the first $N$ ordered eigenvalues together. It does not give a matching lower bound for an isolated higher eigenvalue or a uniform rate when $N$ grows with $p$.
