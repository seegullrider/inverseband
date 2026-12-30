# Sharp Fourier approximation of Bloch eigenvalue profiles

[Theorem in Lean](BlochApprox.lean) · [Proof guide](docs/proof.md) · [中文说明](docs/overview-zh.md)

How accurately can trigonometric polynomials approximate a family of periodic Schrödinger spectra? If the polynomial and the original function obey the same uniform bound **before Gaussian smoothing**, the Hausdorff distance between the two families decays as $\Theta(p^{-2})$.

The lower bound holds against **every** polynomial of degree at most $p$ in each variable. One fixed profile witnesses the rate at every cutoff. The proof is formalized in Lean 4 with mathlib.

## The theorem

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

where $\mu$ is normalized Lebesgue measure on the zone. Set $\mathcal S_N=F_N(\mathcal U)$ and $\mathcal S_{N,p}=F_N(\mathcal U_p)$. The operator retains all Fourier modes at every $p$. Its [periodic H² domain](BlochApprox/BlochSobolev.lean) and the [action on plane waves](BlochApprox/FourierDifferential.lean) are also formalized.

**For every $\varepsilon>0$ there are $V\in\mathcal U$ and $a>0$** with $0<\int(M-V)<\varepsilon$ such that, simultaneously for all $N\ge1$ and $p\ge0$,

$$
\frac{a}{\sqrt{N}(p+1)^2}
\le d_N\big(F_N(V),\mathcal S_{N,p}\big)
\le d_{H,N}\big(\mathcal S_N,\mathcal S_{N,p}\big)
\le \frac{C(B,M,\sigma)}{(p+2)^2}.
$$

Here $d_N(f,A)$ is the distance from a profile $f$ to a set $A$ in the stated norm, and $d_{H,N}$ is the corresponding Hausdorff distance. The [upper bound](BlochApprox/QuadraticBound.lean) permits

$$
C(B,M,\sigma)=\frac{\pi^2 M}{2}
\left(\sum_{m\in\mathbb Z^2}\lVert m\rVert^4
e^{-\sigma^2\lVert Bm\rVert^2}\right)^{1/2}.
$$

For each fixed $N$, [infinitely many distinct profiles](BlochApprox/SharpTargets.lean) attain the order $p^{-2}$. The lower constant may depend on the parameters and on the witness. The proof allows crossings and tied shortest reciprocal vectors.

## What converges to zero?

For any square-integrable profile $T$, the distance from $T$ to $\mathcal S_{N,p}$ decreases to its distance to $\mathcal S_N$. The limit is zero exactly when $T\in\mathcal S_N$. A constant function already belongs to every Fourier class, so some profiles have zero error from the start.

The uniform difference of the two distance functions is exactly the Hausdorff distance at each cutoff. This identity allows the same rate to be expressed either geometrically or as a statement about approximation errors.

## Prior work and contribution

[Bakhta, Ehrlacher and Gontier (2020), §4.1](https://www.numdam.org/item/10.1051/cocv/2019031.pdf#page=13) already formulated minimization over a full finite Fourier class in a one-dimensional band problem. Here the question is how fast the best possible error decreases as the degree grows, with a common amplitude bound before smoothing.

The upper bound uses the sine coefficients in [Weiße et al. (2006), equations (66)–(69)](https://arxiv.org/pdf/cond-mat/0504627#page=8). The main step in the lower bound is to choose one profile using two averages of the lowest eigenvalue. A pair of admissible perturbations then separates that profile from **every** polynomial competitor, even when all coefficients are chosen afresh at each degree.

The [proof guide](docs/proof.md) identifies the sources for each step and explains the separation argument. The [BibTeX bibliography](docs/references.bib) includes the mathematical and formalization references.

## Check the proof

Install Git and the Lean toolchain manager [elan](https://github.com/leanprover/elan). From the repository root run

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```

The proof uses [Lean 4](https://doi.org/10.1007/978-3-030-79876-5_37) (v4.19.0). The [manifest](lake-manifest.json) pins [mathlib](https://arxiv.org/abs/1910.09336) and its dependencies. The [audit](Audit.lean) imports the library, shows the main statements and reports their axiom dependencies. The only permitted dependencies in the audit are `propext`, `Classical.choice` and `Quot.sound`.

| Result | Lean declaration |
|---|---|
| Hausdorff rate | [BlochApprox.sharp_hausdorff](BlochApprox.lean) |
| Uniform difference of distance functions | [BlochApprox.sharp_rate](BlochApprox.lean) |
| Equality at each cutoff | [Many.hausdorff_eq](BlochApprox/ProfileDistance.lean) and [Many.worst_eq_worstFit](BlochApprox/TargetEquivalence.lean) |
| Common witness and finite bounds | [Many.general_sandwich](BlochApprox/GeneralSharpness.lean) |
| Lower bound against every polynomial | [Response.obstruction](BlochApprox/GeneralObstruction.lean) |
| Criterion for zero limiting error | [Many.tendsto_zero_iff](BlochApprox/ProfileLimit.lean) |
| Infinitely many sharp profiles | [Many.infinitely_many_targets](BlochApprox/SharpTargets.lean) |

The short names in the table are relative to `BlochApprox.Harmonics`.
