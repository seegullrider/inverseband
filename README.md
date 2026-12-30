# Sharp Fourier approximation of Bloch bands

[Four-page proof](docs/bloch_short_proof.pdf) · [Theorems in Lean](BlochApprox/ND/Sharp.lean) · [Proof guide](docs/guide.md) · [中文说明](docs/overview-zh.md)

A periodic source is bounded in amplitude and smoothed by convolution. How well can its Bloch bands be fitted if the source is restricted to Fourier degree $p$ and **all coefficients may be reoptimized at every degree**?

For every fixed number of bands, the worst-case best RMS error over attainable targets is $\Theta(p^{-2})$. A single target witnesses the lower bound for **all** degrees and band counts. Two averages of the lowest band already suffice to detect the obstruction.

## The theorem

Take any $d\ge 1$, $B\in GL_d(\mathbb R)$ and $c,M>0$. On the unit torus let $G$ be a real, nonconstant $C^1$ kernel with integral one. The kernel may change sign. Let $\mathcal U$ be the real measurable sources with $|U|\le M$ and $\mathcal U_p$ the subclass with Fourier support in $[-p,p]^d$.

In the Fourier basis $e_j(x)=\exp(2\pi i j\cdot x)$, define

$$
H_U(k)=T_k+\mathsf{M}_{G\ast U},\qquad
T_k e_j=c\lVert Bj+k\rVert^2 e_j,\qquad j\in\mathbb Z^d.
$$

Here $\mathsf{M}_{G\ast U}$ acts by multiplication in position space. The cutoff and the amplitude bound apply to $U$ **before convolution**. The [operator](BlochApprox/ND/Bands.lean) retains every wave mode.

Let $\Omega$ be the first Brillouin zone and $O\subseteq\Omega$ any measurable subset of positive volume. For the first $N$ eigenvalues ordered with multiplicity, use the RMS error

$$
R_{N,O}(U,V)^2=
\frac{1}{N|\Omega|}\sum_{n=1}^{N}\int_O
|E_n(U,k)-E_n(V,k)|^2\thinspace \mathrm{d}k.
$$

The denominator uses the volume of the whole zone. After reoptimizing all coefficients, the worst-case error over attainable targets is

$$
\mathcal E_{N,O}(p)=\sup_{V\in\mathcal U}\inf_{U\in\mathcal U_p} R_{N,O}(U,V).
$$

For every $\varepsilon>0$ one can choose **a single source** $V\in\mathcal U$ with $0<\int(M-V)<\varepsilon$ and a constant $a>0$. For each $N\ge1$ there is a constant $C_N>0$ such that for every integer $p\ge0$,

$$
\frac{a}{\sqrt{N}(p+1)^2}
\le \inf_{U\in\mathcal U_p}R_{N,O}(U,V)
\le \mathcal E_{N,O}(p)
\le \mathcal E_{N,\Omega}(p)
\le \frac{C_N}{(p+2)^2}.
$$

No gap hypothesis is imposed on the observed bands. The window can have empty interior. The lower constant may depend on the window, kernel, lattice, physical parameters and $\varepsilon$.

| Assumption on $G$ | Upper bound | Lean proof |
|---|---|---|
| Continuous first partial derivatives | $C_N$ may depend on $N,B,c$ | [Fixed band count](BlochApprox/ND/FormComparison.lean) |
| Also continuous pure second partials | A common constant for all $N,B,c$ | [All ordered energies](BlochApprox/ND/Upper.lean) |

The lower bound has a factor $1/\sqrt{N}$. The two-sided asymptotic is for fixed $N$.

## What forces the rate?

- [Two disjoint regions](BlochApprox/ND/TwoMeans.lean) can be chosen using only the lattice and $O$. The sum of the absolute errors in the two regional averages of $E_1$ has a lower bound of order $(p+1)^{-2}$. For a nonnegative kernel, [one average](BlochApprox/ND/Exact.lean) of any individual ordered band can always be matched by a constant source.
- [A three-mode example](BlochApprox/ND/Cosine.lean) takes $G(x)=1+\alpha\cos(2\pi j\cdot x)$ with $j\ne0$ and $\alpha\ne0$. Every potential has Fourier support inside $\lbrace 0,j,-j\rbrace$, yet the sharp rate persists. A constant kernel only sees the mean and gives zero error for every cutoff.
- [A slope budget](BlochApprox/ND/SlopeSharp.lean) gives the same exponent. Allow every bounded source with coordinate Lipschitz constant at most $L$. The worst-case best RMS error is $\Theta(L^{-2})$ for fixed $N$.

## A slope bound without quadratic growth

The [abstract curvature theorem](docs/curvature.md) also holds for $W^{1,1}$ kernels and prescribed mass. A [one-dimensional counterexample](BlochApprox/ND/Counterexample.lean) has tangent Hessian $8$ at every maximizer, yet the loss is exactly $\delta^4$ along a family at $L^1$ distance $\delta$ from the entire optimizer set. Even smooth competitors violate local quadratic growth. These extensions concern the abstract theorem. The band estimates above retain their stated hypotheses.

## Arbitrary target data

Let $S$ and $S_p$ be the full and degree-limited profile images in the RMS Hilbert space on $O$. Both sets are compact. The best fits are attained and at each cutoff

$$
\mathcal E_{N,O}(p)=d_H(S,S_p)=\sup_T\bigl(d(T,S_p)-d(T,S)\bigr).
$$

For any square-integrable target $T$, [the limiting error](BlochApprox/ND/Ambient.lean) is $d(T,S)$. It vanishes exactly for attainable data. [Infinitely many distinct profiles](BlochApprox/ND/Infinite.lean) have sharp order, accumulating at the constant-source profile.

## Background and authorship

[Bakhta, Ehrlacher and Gontier (2020), §4.1](https://www.numdam.org/item/10.1051/cocv/2019031.pdf#page=13) optimize a finite Fourier potential in a one-dimensional inverse Hill problem. The question studied here is the asymptotic cost of a cutoff on a bounded source before smoothing, with a continuum of momenta and a full spectral operator. The [proof guide](docs/guide.md) explains the roles of classical perturbation theory, Bernstein's inequality and a positive kernel built from the sine coefficients of [Weiße et al. (2006)](https://arxiv.org/pdf/cond-mat/0504627#page=8).

The human contributor posed the problem and directed the research. AI systems produced most of the mathematical derivation and Lean proofs. The formal statements and their dependencies can be checked independently.

The [original planar Gaussian proof](docs/proof.md) remains available, including its explicit upper constant, periodic $H^2$ domain and plane-wave calculation. See also the [bibliography](docs/references.bib).

## Check the proof

Install Git and [elan](https://github.com/leanprover/elan). Run the following from the repository root.

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```

The project pins [Lean 4](lean-toolchain) v4.19.0 and [mathlib](lake-manifest.json). [Audit.lean](Audit.lean) prints the main statements and checks the axiom dependencies of every theorem in the project's modules, including private lemmas. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

[Library entry point](BlochApprox.lean) · [General theory](BlochApprox/ND.lean) · [LaTeX source](docs/bloch_short_proof.tex)
