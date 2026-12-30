# Reading the general proof

[Theorem](../README.md) · [Four-page proof](bloch_short_proof.pdf) · [Lean entry point](../BlochApprox/ND.lean) · [中文说明](overview-zh.md)

All short names below are relative to `BlochApprox.ND`. The paper uses $E_1$ for the lowest band. Lean uses index `0`. The parameter $p$ limits the source, and $N$ counts an initial block of ordered eigenvalues including the lowest one.

## The statements to inspect first

| Result | Declaration |
|---|---|
| One target, every $N,p$, upper constant $C_N$ for $C^1$ kernels | [`sharp_sandwich_c1`](../BlochApprox/ND/Sharp.lean) |
| Best error of that target and worst error both tend to zero with exact order | [`sharp_rate`](../BlochApprox/ND/Sharp.lean) |
| One upper constant for all bands with continuous pure second partials | [`sharp_sandwich`](../BlochApprox/ND/Sharp.lean), [`field_upper`](../BlochApprox/ND/Upper.lean) |
| Slope and Fourier budgets with a shared witness and uniform upper constants | [`joint_sandwich`](../BlochApprox/ND/SlopeSharp.lean) |
| Sharp asymptotic in the real slope budget at fixed $N$ under $C^1$ | [`sharp_slope`](../BlochApprox/ND/SlopeSharp.lean) |
| Two disjoint averages as the only observations | [`two_averages`](../BlochApprox/ND/TwoMeans.lean) |
| One average for a nonnegative kernel, and a constant kernel for every band | [`one_average_exact` and `flat_exact`](../BlochApprox/ND/Exact.lean) |
| All smoothed fields have at most three modes in a sharp example | [`three_modes` and `cosine_rate`](../BlochApprox/ND/Cosine.lean) |

The kernel is a real continuous function on the unit torus. [`smooth1_iff`](../BlochApprox/ND/Regularity.lean) relates differentiability of its translates in the supremum norm to continuous partial derivatives along lifted coordinate lines. `PureC2` also requires the pure second partials to be continuous. Mixed partials are unnecessary. The smoothing kernel can change sign. Positivity of the separate approximation kernel is what preserves the source bound.

## The obstruction before spectral theory

Write $f=M-U$ and $v=G\ast f$. Thus $0\le f\le 2M$. A translation of $v$ has the same spectrum, so distance from a source to its Fourier truncation cannot by itself give a lower bound on best spectral fit. The argument instead tests a straight line tangent to a translation orbit.

[`translation_gap`](../BlochApprox/ND/Obstruction.lean) applies to a continuous scalar objective that is twice continuously differentiable near each maximum and has positive second variation along some translation tangent there. The maximizing source may be discontinuous. For a competitor of slope $L$ take a coordinate step $s=\delta/(1+L)$. [Clip its values](../BlochApprox/ND/Moves.lean) into $[\eta,2M-\eta]$ before forming the translation difference. Adding or subtracting that difference from the original competitor respects the box. After smoothing and division by $s$, the difference approximates a translation derivative. A [central second difference](../BlochApprox/ND/Curvature.lean) then forces a gap of order $s^2$. The comparison sources do not need a Fourier cutoff.

[`convolution_obstruction`](../BlochApprox/ND/Obstruction.lean) constructs such an objective from two observations $A,D$. The first dominates the mass $m=\int f$ and its derivative at zero is the mean. The second starts at quadratic order, with a positive semidefinite quadratic form $q$. Only the **null space** of $q$ needs to be stable under translation and contain constants. If all coordinate derivatives of $w$ belong to that null space, [polarization and averaging over translations](../BlochApprox/ND/Translation.lean) give $q(w)=0$.

[`positive_trial`](../BlochApprox/ND/Trial.lean) and [`uniform_score`](../BlochApprox/ND/Score.lean) control the maxima of $D-4C(A-t)^2$ for small $t$, where $D\le CA^2$. Compactness of the normalized fields and derivatives follows by viewing $f/m$ as a probability density. This is why the witness can have $0<\int(M-V)<\varepsilon$ without imposing smoothness or a prescribed interface on the witness.

The [weak-derivative and prescribed-mass extensions](curvature.md) isolate the role of the box constraint. The same note gives a counterexample to quadratic growth in distance to the optimizer set.

## Why two ordinary band averages work

1. [`band_count`](../BlochApprox/ND/Bands.lean) identifies the variational value with the threshold count of orthonormal solutions of the full Fourier eigenvalue equations. [`op_wave`](../BlochApprox/ND/Potential.lean) identifies the potential action with multiplication in position space. The underlying [variational argument](../BlochApprox/BlochVariational.lean) and [compact resolvent construction](../BlochApprox/BlochSpectrum.lean) work with all reciprocal modes.
2. [`interior_sample`](../BlochApprox/ND/Overlap.lean) removes the null set of free ground-state ties and takes a positive-volume compact subset of $O$. [`disjoint_patches`](../BlochApprox/ND/Disjoint.lean) gives $P,P+a,P-a$ inside it, with $a\cdot Bj\ne0$ for every nonzero $j$. The regions can be chosen before the kinetic coefficient, kernel and cap. Only the *free* ground state on that compact subset requires a [local gap](../BlochApprox/ND/Gap.lean).
3. For the first-band loss $\ell_k(v)=c|k|^2-\lambda_1(T_k-\mathsf{M}_v)$ use $A$ equal to its mean on $P$. Take $D$ to be twice the difference between its mean on $Q=(P+a)\cup(P-a)$ and its mean on $P$. A constant trial wave proves $A\ge\int f$.
4. The [Banach-space implicit equation](../BlochApprox/ND/Implicit.lean) constructs a branch in a space of continuous wave families over a compact parameter set. [`identify_loss`](../BlochApprox/ND/Row.lean) compares this branch with any actual ground eigenvector. [`observe_smooth`](../BlochApprox/ND/Response.lean) calculates both derivatives after averaging. Regularity and the response formula are conclusions of the proof.
5. For $j\ne0$, the free denominator $\Delta_j(k)=c(|Bj+k|^2-|k|^2)$ is positive and affine in $k$ on the chosen sets. Strict convexity of the reciprocal gives a [positive second difference](../BlochApprox/ND/QuadraticKernel.lean) for each mode. Thus $q$ vanishes exactly on constants. A [nonconstant response](../BlochApprox/ND/Sample.lean) exists for every nonconstant kernel.
6. [`pair_control`](../BlochApprox/ND/TwoMeans.lean) realizes the contrast using two ordinary averages over disjoint sets. The [RMS proof](../BlochApprox/ND/LossLower.lean) can use the three translates directly. Cauchy–Schwarz and [the first term of the RMS sum](../BlochApprox/ND/BandDistance.lean) supply the $1/\sqrt N$ factor. [`cutoff_representative`](../BlochApprox/ND/Bernstein.lean) turns the slope bound into the [global Fourier lower bound](../BlochApprox/ND/FourierLower.lean) for every admissible choice of coefficients.

## Two ways to obtain the upper bound

The [tensor kernel](../BlochApprox/ND/Tensor.lean) is nonnegative, normalized, even in each coordinate and supported in the Fourier box. Its one-dimensional factor is the squared modulus of the polynomial with coefficients $\sin(\pi(j+1)/(p+2))$, divided by their squared norm. [Convolution](../BlochApprox/ND/Convolution.lean) preserves the cap, has the desired cutoff and commutes with smoothing.

For fixed $N$, [`bounded_comparison`](../BlochApprox/ND/FormComparison.lean) restricts the exact min–max calculation to subspaces with a common kinetic-energy bound. [Translations of a unit trial wave](../BlochApprox/ND/WaveShift.lean) then change it in $L^2$ by $O_N(|s|)$. For $D_u(v)=\int v|u|^2$, a change of variables gives

$$
D_u(\tau_s v+\tau_{-s}v-2v)
=(D_u-D_{\tau_s u})(\tau_s v-v).
$$

[`energyShift_bound`](../BlochApprox/ND/Expectation.lean) estimates the first difference of the wave and the first difference of the field separately. Each gives one power of $|s|$. [`rayleigh_jackson`](../BlochApprox/ND/RayleighKernel.lean) averages the resulting bound. This yields the $C^1$ upper bound with $C_N$.

With continuous pure second partials, apply [`jackson`](../BlochApprox/ND/Jackson.lean) directly to $G$. The sup-norm field error bounds **all** eigenvalue errors by min–max, uniformly in $N,B,c$. [`slope_upper`](../BlochApprox/ND/SlopeUpper.lean) transfers the degree bound to the coordinate slope budget, including zero.

## From best fits to a distance between sets

[`fit` and `radius`](../BlochApprox/ND/Optimization.lean) are real infima and suprema. [`dist_eq_rms`](../BlochApprox/ND/Profiles.lean) embeds profiles into the Euclidean sum of $N$ real $L^2(O)$ spaces. Each component is scaled by $1/\sqrt{N|\Omega|}$, including when $O$ is small.

The [compactness of the smoothed fields](../BlochApprox/ND/BoundedImages.lean) gives [compact profile images and best fits](../BlochApprox/ND/ImageDistance.lean) for every square-integrable target. For nested sets, [two metric identities](../BlochApprox/ND/NestedSets.lean) give the Hausdorff and uniform excess formulations. [`sharp_hausdorff`, `sharp_excess` and `tendsto_zero_iff`](../BlochApprox/ND/Ambient.lean) record the results. [`sharp_accumulation`](../BlochApprox/ND/Infinite.lean) shows why there are infinitely many distinct sharp profiles.

## Mathematical sources and scope

- [Bakhta, Ehrlacher and Gontier (2020), Theorem 2.3 and §4.1](https://www.numdam.org/item/10.1051/cocv/2019031.pdf) study a one-dimensional inverse Hill problem. Their numerical model optimizes over Fourier coefficients of the potential and separates that cutoff from the eigensolver basis and sampled momenta. Here a bounded source is constrained before convolution. The theorem estimates the continuous spectral error after global reoptimization as the degree grows. It does not establish a rate for their discretized model.
- [Kloeckner (2019), Proposition 4.7, revised preprint](https://arxiv.org/pdf/1703.09425v2#page=14) gives the simple isolated eigenvalue derivative formulas. The [Feshbach–Schur treatment by Dusson, Sigal and Stamm](https://arxiv.org/abs/2105.02058) is related background. The compact-family calculation above uses an explicit reduced inverse, treating the unbounded kinetic diagonal separately.
- [Queffélec and Zarouf (2019), Theorem 1.1](https://arxiv.org/pdf/1903.10801#page=3) give the classical Bernstein inequality. In unit-period coordinates it yields $2\pi p M$. Lean proves the sufficient bound $4\pi(p+1)M$ with two shifted Fejér probes.
- [Weiße et al. (2006), equations (66)–(69)](https://arxiv.org/pdf/cond-mat/0504627#page=8) give the sine coefficients used for positive approximation. The [earlier planar proof](proof.md) discusses Fejér's extremal problem and quadratic stability estimates for box-constrained controls.

The two-observation argument grew out of the earlier planar result. The general proof replaces its special choice of momenta with translated regions and isolates the curvature argument from spectral theory. The contribution claimed here is the stated set of bounds and their formal proof. A proof assistant checks implications from definitions and hypotheses. It cannot establish priority.

[BibTeX references](references.bib)
