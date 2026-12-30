# The planar Gaussian theorem

[General theorem](../README.md) · [Four-page proof](bloch_short_proof.pdf) · [Guide to the general argument](guide.md)

This earlier proof treats the full Brillouin zone in two dimensions. It also gives an explicit upper constant for the Gaussian multiplier.

Let $B\in GL_2(\mathbb R)$ and $c,M,\sigma>0$. Work on the unit torus with normalized Haar measure. Write $\mathcal U$ for the measurable real functions with $|U|\le M$ and $\mathcal U_p$ for the subclass with Fourier support in $[-p,p]^2$.

For quasi-momentum $k$ in the first Brillouin zone of $B\mathbb Z^2$, consider the operator on $\ell^2(\mathbb Z^2)$ given by

$$
(H_U(k)\psi)_j
= c\lVert Bj+k\rVert^2\psi_j
+\sum_{m\in\mathbb Z^2}
e^{-\sigma^2\lVert Bm\rVert^2/2}\widehat U(m)\psi_{j-m}.
$$

Let $F_N(U)$ be its first $N$ ordered eigenvalues as functions of $k$, counted with multiplicity. Equip the profile space with the norm

$$
\lVert f\rVert_N^2=\frac1N\sum_{j=1}^N\int |f_j(k)|^2\thinspace d\mu(k),
$$

where $\mu$ is normalized Lebesgue measure on the zone. Set $\mathcal S_N=F_N(\mathcal U)$ and $\mathcal S_{N,p}=F_N(\mathcal U_p)$. The operator retains all Fourier modes at every $p$. Its [periodic H² domain](../BlochApprox/BlochSobolev.lean) and the [action on plane waves](../BlochApprox/FourierDifferential.lean) are also formalized.

**For every $\varepsilon>0$ there are $V\in\mathcal U$ and $a>0$** with $0<\int(M-V)<\varepsilon$ such that, simultaneously for all $N\ge1$ and $p\ge0$,

$$
\frac{a}{\sqrt{N}(p+1)^2}
\le d_N\big(F_N(V),\mathcal S_{N,p}\big)
\le d_{H,N}\big(\mathcal S_N,\mathcal S_{N,p}\big)
\le \frac{C(B,M,\sigma)}{(p+2)^2}.
$$

Here $d_N(f,A)$ is the distance from a profile $f$ to a set $A$ in the stated norm, and $d_{H,N}$ is the corresponding Hausdorff distance. The [upper bound](../BlochApprox/QuadraticBound.lean) permits

$$
C(B,M,\sigma)=\frac{\pi^2 M}{2}
\left(\sum_{m\in\mathbb Z^2}\lVert m\rVert^4
e^{-\sigma^2\lVert Bm\rVert^2}\right)^{1/2}.
$$

For each fixed $N$, [infinitely many distinct profiles](../BlochApprox/SharpTargets.lean) attain the order $p^{-2}$. The lower constant may depend on the parameters and on the witness. The proof allows crossings and tied shortest reciprocal vectors.

## Planar theorems in Lean

| Result | Lean declaration |
|---|---|
| Hausdorff rate | [BlochApprox.sharp_hausdorff](../BlochApprox.lean) |
| Uniform difference of distance functions | [BlochApprox.sharp_rate](../BlochApprox.lean) |
| Equality at each cutoff | [Many.hausdorff_eq](../BlochApprox/ProfileDistance.lean) and [Many.worst_eq_worstFit](../BlochApprox/TargetEquivalence.lean) |
| Common witness and finite bounds | [Many.general_sandwich](../BlochApprox/GeneralSharpness.lean) |
| Lower bound against every polynomial | [Response.obstruction](../BlochApprox/GeneralObstruction.lean) |
| Criterion for zero limiting error | [Many.tendsto_zero_iff](../BlochApprox/ProfileLimit.lean) |
| Infinitely many sharp profiles | [Many.infinitely_many_targets](../BlochApprox/SharpTargets.lean) |

The short names in the table are relative to `BlochApprox.Harmonics`.

Write $g_j=\exp(-\sigma^2\lVert Bj\rVert^2/2)$, let $G$ be the periodic kernel with these Fourier coefficients, and denote the lowest eigenvalue by $E_U(k)$. The two sides of the estimate use different features of the problem. A positive kernel gives the upper bound for every ordered eigenvalue. The lower bound uses two averages of $E_U$ to separate one fixed profile from every polynomial class.

## The question and its precedents

[Bakhta (2016), slide 16, equation (1)](https://www.rocq.inria.fr/semdoc/Presentations/20160419_AthmaneBakhta.pdf#page=16) formulates a sum of integrated squared errors over the first several bands. For fixed $N$, dividing that sum by $N$ and taking a square root preserves the minimizers. [Bakhta, Ehrlacher and Gontier (2020), equation (2.7) and Theorem 2.3](https://www.numdam.org/item/10.1051/cocv/2019031.pdf#page=6) prove existence for a one-dimensional first-band problem under their hypotheses on the target and measure potentials.

Their [equations (4.3)–(4.4)](https://www.numdam.org/item/10.1051/cocv/2019031.pdf#page=13) distinguish the degree of the potential from the size of the eigensolver basis and the number of sampled momenta. The minimization already ranges over all the coefficients of the finite Fourier class. Here we vary the degree of the bounded input, retain the infinite-dimensional operator and integrate over the entire zone. We seek a lower bound that survives taking the infimum over that whole class.

The argument for the upper bound begins with a known kernel. For the lower bound we construct a functional of the spectrum whose value can be increased by a controlled amount starting from any polynomial competitor. A maximizer over the full class then supplies the same profile for all degrees. The [BibTeX bibliography](references.bib) collects the references.

## The spectral metric

For the standard description of ordered Bloch eigenvalues and continuity in quasi-momentum, see [Kuchment (2016), Lemma 5.2 and Theorem 5.5](https://arxiv.org/pdf/1510.00971#page=26).

On a plane wave of frequency $Bj$ the [covariant Laplacian](../BlochApprox/FourierDifferential.lean) $c(-i\nabla+k)^2$ acts by multiplication by $c\lVert Bj+k\rVert^2$. The [operator domain](../BlochApprox/BlochSobolev.lean) in Fourier coordinates is periodic $H^2$, characterized by $(\lVert Bj\rVert^2\psi_j)_j\in\ell^2$ for $\psi\in\ell^2$. It is independent of $k$ and the bounded potential.

The kinetic energy is diagonal in the Fourier basis, with entries tending to infinity. Multiplication by the real continuous function $G\ast U$ is a bounded self-adjoint perturbation. The [compact resolvent](../BlochApprox/BlochResolvent.lean), [ordered spectrum](../BlochApprox/BlochSpectrum.lean) and [variational estimates](../BlochApprox/BlochVariational.lean) give, for every index $i$ and every $k$,

$$
\big|\lambda_i(H_U(k))-\lambda_i(H_W(k))\big|
\le \lVert G\ast (U-W)\rVert_\infty.
$$

This is the [min–max principle, Teschl (2014), Theorem 4.14](https://radon.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=153) applied in both directions. Every normalized trial state sees a change in its Rayleigh quotient of at most the uniform norm on the right. This estimate survives crossings.

A related weak-star compactness argument appears in [Kao and Osting (2019), Theorem 1.1](https://www.numdam.org/item/10.1051/cocv/2018029.pdf#page=3) for maximizing a gap-to-midgap ratio over bounded periodic potentials. Here the smoothing gives a direct route to continuity. The weights $g_j$ are summable, so on the bounded ball the map $U\mapsto G\ast U$ is continuous from the weak-star topology to the uniform norm. Indeed, finitely many Fourier coefficients vary continuously and the tails are uniformly small. The ball is weak-star compact and the Fourier constraints are weak-star closed. Hence both spectral images are compact and all the distances below are attained.

Let $D_p(T)$ and $D(T)$ be the distances from $T$ to $\mathcal S_{N,p}$ and $\mathcal S_N$, respectively. By inclusion and the triangle inequality,

$$
d_{H,N}(\mathcal S_N,\mathcal S_{N,p})
=\sup_{V\in\mathcal U}D_p(F_N(V))
=\sup_T \big(D_p(T)-D(T)\big).
$$

The distance-function identity is a standard metric fact, recorded for general nonempty closed sets by [Beer (1987), pp. 81–82](https://doi.org/10.1017/S000497270001306X). Inclusion fixes the sign of the difference here. For the last equality, compare $T$ first with a nearest point of $\mathcal S_N$ and then with the smaller set. The reverse inequality follows by taking $T$ in $\mathcal S_N$. The Lean proofs use [the Hilbert space with RMS normalization](../BlochApprox/ProfileDistance.lean) and [the two distance functions](../BlochApprox/TargetEquivalence.lean).

## Upper bound by a positive kernel

Set $\theta=\pi/(p+2)$, $b_j=\sin((j+1)\theta)$ for $0\le j\le p$, and $b_j=0$ otherwise. The positive trigonometric kernel

$$
K_p(x)=\frac{\left|\sum_{j=0}^p b_j e^{2\pi i j x}\right|^2}
{\sum_{j=0}^p b_j^2}
$$

has integral one. Its multipliers $q_h=\sum_j b_j b_{j+h}/\sum_j b_j^2$ lie in $[0,1]$ and $q_1=\cos\theta$ by the sine recurrence. The choice of coefficients comes from [Weiße, Wellein, Alvermann and Fehske (2006), equations (66)–(69)](https://arxiv.org/pdf/cond-mat/0504627#page=8). Take their mode $k=1$ and their kernel length $N=p+1$. That length is unrelated to the number of bands in this article.

The reason to use this kernel is visible in its first multiplier. The ordinary Fejér mean loses $1/(p+1)$ there. The sine coefficients reduce the loss to $1-\cos\theta$. In fact, Fejér's coefficient inequality (1916), reproduced with an extremizer in [Babenko (2016), equations (2)–(3)](https://umjuran.ru/index.php/umj/article/view/39), bounds the modulus of this multiplier by $\cos\theta$ for a nonnegative trigonometric kernel of degree at most $p$ and integral one. Lean verifies the multiplier directly. Extremality among kernels alone gives no lower bound for the distance to the full polynomial image.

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

The choice of regions follows the energy denominators in the nearly free electron expansion. Close to a crossing, a Fourier mode that couples the two nearby free energies has a much larger effect. See [MIT 6.730, Lecture 17, slides 13–15](https://ocw.mit.edu/courses/6-730-physics-for-solid-state-applications-spring-2003/e182b0996334c394ec34d67dbf414502_lecture_17b.pdf#page=13) for the perturbative picture. For the lower bound we need to emphasize one mode while keeping every denominator strictly positive. We also need regions of positive measure so that taking an average is continuous in the RMS norm.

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

Splitting off the constant mode is related to the projection method described by [Dusson, Sigal and Stamm (2021), Theorem 1.2 and Corollary 1.3](https://arxiv.org/pdf/2105.02058#page=4). Their Feshbach–Schur reduction eliminates the complementary component. Here we retain $w$ and take differences of the coupled equations directly. This gives control of the remainder when the size of the perturbation also tends to zero.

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

Such a choice exists since $g_n>0$ and the left side of the second inequality is cubic in $t$. Choose the regions with $d\le\min(M/t,\varepsilon/(4t))$.

The central average tracks the mean deficit. Subtracting it from the edge average cancels the common leading term $m$ and reveals the selected harmonic. The quadratic penalty keeps the field small whenever the score is high, even though candidates may choose their mean freely. These two requirements lead to the functional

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

The classical [Bernstein inequality, Queffélec and Zarouf (2019), Theorem 1.1](https://arxiv.org/pdf/1903.10801#page=3), gives the sharper coefficient $2\pi p M$ in period-one coordinates. The Lean proof derives the sufficient bound displayed above directly. The difference of two frequency shifts of the Fejér multiplier, scaled by $p+1$, equals the signed frequency throughout the cutoff interval. The corresponding two averages bound the derivative.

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

## Relation to quadratic stability estimates

Two related estimates help distinguish which quantity is quadratic. [Casas, D. Wachsmuth and G. Wachsmuth (2018), Theorem 2.3, equation (2.8) in the preprint](https://arxiv.org/pdf/1707.06880#page=4) bound a first variation below by a squared input distance under hypotheses on the derivative and the box constraint. [Mazari and Ruiz-Balet (2022), Theorem I, equation (6) in the preprint](https://arxiv.org/pdf/2010.10798#page=7) bound a Dirichlet eigenvalue deficit below by a squared distance to optimal potentials under fixed mass and additional regularity and stability assumptions.

These results provide points of comparison. The argument above allows a free mean and works directly with differences of a functional of the first band. Translating a periodic potential can change the input while preserving its band functions. A bound on input error alone would therefore leave a gap. The estimate used here compares a polynomial with both signs of a clipped translation difference. Its gain is quadratic in the translation length, and the sign with positive gain can depend on the polynomial. The maximizing profile is fixed before that choice.
