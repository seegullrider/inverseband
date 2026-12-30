import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Continuity and compactness of variational Bloch profiles

A source is an element of the weak dual of the density space. On its bounded
ball, the source pairing converges uniformly on any compact family of
densities. We use this to prove continuity of a finite collection of
Courant–Fischer band profiles and existence for the integrated least-squares
objective. No momentum or trial-space finiteness is assumed.
-/

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal BigOperators

noncomputable section

namespace BlochApprox

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The operator-norm ball endowed with the weak-star topology. -/
def sourceBall (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (M : ℝ) :
    Set (WeakDual ℝ E) :=
  WeakDual.toNormedDual ⁻¹' Metric.closedBall 0 M

theorem sourceBall_compact (M : ℝ) : IsCompact (sourceBall E M) :=
  WeakDual.isCompact_closedBall ℝ 0 M

theorem mem_sourceBall {M : ℝ} {V : WeakDual ℝ E} :
    V ∈ sourceBall E M ↔ ‖WeakDual.toNormedDual V‖ ≤ M := by
  simp [sourceBall, Metric.mem_closedBall, dist_zero_right]

private theorem abs_apply_le (V : WeakDual ℝ E) (x : E) :
    |V x| ≤ ‖WeakDual.toNormedDual V‖ * ‖x‖ := by
  simpa only [Real.norm_eq_abs] using (WeakDual.toNormedDual V).le_opNorm x

/-- Weak-star convergence on a bounded ball is uniform on compact test sets. -/
theorem eventually_uniform_pairing {M : ℝ} (hM : 0 ≤ M)
    {D : Set E} (hD : IsCompact D) {V : WeakDual ℝ E}
    (hV : V ∈ sourceBall E M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ W in 𝓝[sourceBall E M] V, ∀ x ∈ D, |W x - V x| < ε := by
  let δ := ε / (4 * (M + 1))
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨centers, _, hfin, hcover⟩ := hD.finite_cover_balls hδ
  have hcenters : ∀ᶠ W in 𝓝[sourceBall E M] V,
      ∀ c ∈ centers, |W c - V c| < ε / 2 := by
    refine hfin.eventually_all.2 ?_
    intro c _
    have h := (WeakDual.eval_continuous c).continuousAt.continuousWithinAt
      (s := sourceBall E M) (x := V)
    simpa only [Real.dist_eq] using
      Metric.continuousWithinAt_iff'.1 h (ε / 2) (by linarith)
  filter_upwards [hcenters, self_mem_nhdsWithin] with W hWc hW
  intro x hx
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hcover hx)
  have hn : ‖x - c‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hxc
  have hclose (A : WeakDual ℝ E) (hA : A ∈ sourceBall E M) :
      |A (x - c)| ≤ M * δ :=
    (abs_apply_le A (x - c)).trans
      (mul_le_mul (mem_sourceBall.1 hA) hn.le (norm_nonneg _) hM)
  have hscale : (M + 1) * δ = ε / 4 := by
    have hmul : δ * (4 * (M + 1)) = ε :=
      div_mul_cancel₀ _ (by linarith)
    nlinarith only [hmul]
  have hsmall : M * δ ≤ ε / 4 := by linarith [hδ.le]
  have hsum : W x - V x = W (x - c) + (W c - V c) - V (x - c) := by
    change (WeakDual.toNormedDual W) x - (WeakDual.toNormedDual V) x =
      (WeakDual.toNormedDual W) (x - c) +
        ((WeakDual.toNormedDual W) c - (WeakDual.toNormedDual V) c) -
        (WeakDual.toNormedDual V) (x - c)
    rw [map_sub, map_sub]
    linarith
  rw [hsum]
  have htri := (abs_sub _ _).trans
    (add_le_add_right (abs_add (W (x - c)) (W c - V c)) |V (x - c)|)
  exact htri.trans_lt (by linarith [hclose W hW, hclose V hV, hWc c hc])

private theorem sup_le_add {α : Type*} [Nonempty α] {f g : α → ℝ} {d : ℝ}
    (hg : BddAbove (range g)) (h : ∀ x, f x ≤ g x + d) :
    sSup (range f) ≤ sSup (range g) + d := by
  refine csSup_le (range_nonempty f) ?_
  rintro _ ⟨x, rfl⟩
  exact (h x).trans (add_le_add_right (le_csSup hg (mem_range_self x)) d)

private theorem inf_le_add {α : Type*} [Nonempty α] {f g : α → ℝ} {d : ℝ}
    (hf : BddBelow (range f)) (h : ∀ x, f x ≤ g x + d) :
    sInf (range f) ≤ sInf (range g) + d := by
  have hlo : sInf (range f) - d ≤ sInf (range g) := by
    refine le_csInf (range_nonempty g) ?_
    rintro _ ⟨x, rfl⟩
    linarith [csInf_le hf (mem_range_self x), h x]
  linarith

private theorem inf_restrict_of_cutoff {α : Type*} (keep : α → Prop) (f : α → ℝ)
    (hf : BddBelow (range f)) {cutoff : ℝ}
    (href : ∃ t, keep t ∧ f t ≤ cutoff)
    (hout : ∀ t, ¬ keep t → cutoff ≤ f t) :
    sInf (range fun t : {t // keep t} => f t) = sInf (range f) := by
  obtain ⟨ref, href, href_le⟩ := href
  let fsub := fun t : {t // keep t} => f t
  have hsubset : range fsub ⊆ range f := by
    rintro _ ⟨t, rfl⟩
    exact mem_range_self t.val
  have hsub := hf.mono hsubset
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨f ref, mem_range_self ref⟩ ?_
    rintro _ ⟨t, rfl⟩
    by_cases ht : keep t
    · exact csInf_le hsub (mem_range_self (⟨t, ht⟩ : {t // keep t}))
    · exact ((csInf_le hsub (mem_range_self (⟨ref, href⟩ : {t // keep t}))).trans
        href_le).trans (hout t ht)
  · refine le_csInf ⟨f ref, mem_range_self (⟨ref, href⟩ : {t // keep t})⟩ ?_
    intro x hx
    exact csInf_le hf (hsubset hx)

/-- Common kinetic restriction for a min-max formula. A retained reference
space has kinetic energy at most A on all its unit states. Each excluded
space has a unit state with kinetic energy at least A + 2M. For every
potential contribution bounded in magnitude by M, the restriction leaves the
variational band unchanged. -/
theorem minmax_restrict_kinetic {T : Type*} {State : T → Type*}
    (keep : T → Prop) (kinetic potential : (t : T) → State t → ℝ)
    {A M : ℝ}
    (hne : ∀ t, Nonempty (State t))
    (hkin : ∀ t u, 0 ≤ kinetic t u)
    (hpotential : ∀ t u, |potential t u| ≤ M)
    (hfinite : ∀ t, BddAbove (range fun u => kinetic t u + potential t u))
    (href : ∃ t, keep t ∧ ∀ u, kinetic t u ≤ A)
    (hout : ∀ t, ¬ keep t → ∃ u, A + 2 * M ≤ kinetic t u) :
    sInf (range fun t : {t // keep t} =>
      sSup (range fun u => kinetic t.val u + potential t.val u)) =
    sInf (range fun t : T =>
      sSup (range fun u => kinetic t u + potential t u)) := by
  let bound := fun t : T => sSup (range fun u => kinetic t u + potential t u)
  apply inf_restrict_of_cutoff keep bound (cutoff := A + M)
  · refine ⟨-M, ?_⟩
    rintro _ ⟨t, rfl⟩
    obtain ⟨u⟩ := hne t
    have hlow := (abs_le.1 (hpotential t u)).1
    exact (show -M ≤ kinetic t u + potential t u by linarith [hkin t u]).trans
      (le_csSup (hfinite t) (mem_range_self u))
  · obtain ⟨t, ht, htA⟩ := href
    haveI := hne t
    refine ⟨t, ht, csSup_le (range_nonempty _) ?_⟩
    rintro _ ⟨u, rfl⟩
    exact add_le_add (htA u) (abs_le.1 (hpotential t u)).2
  · intro t ht
    obtain ⟨u, hu⟩ := hout t ht
    have hlow := (abs_le.1 (hpotential t u)).1
    exact (show A + M ≤ kinetic t u + potential t u by linarith).trans
      (le_csSup (hfinite t) (mem_range_self u))

section FourierCompactness

variable {I : Type*}
local instance instVariationalProfilesLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The bounded kinetic-energy ball in Fourier coordinates. The inequalities
over finite sums express a uniform bound on the full nonnegative series. -/
def fourierEnergyBall (w : I → ℝ) (B : ℝ) : Set (lp (fun _ : I => ℂ) 2) :=
  {f | ‖f‖ ≤ 1 ∧ ∀ s : Finset I, (∑ i ∈ s, w i * ‖f i‖ ^ 2) ≤ B}

/-- A Rellich-type compactness result in Fourier coordinates, valid whenever
the kinetic weights have finite sublevel sets. -/
theorem fourierEnergyBall_compactClosure (w : I → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ i, 0 ≤ w i) (hsub : ∀ A : ℝ, {i | w i ≤ A}.Finite) :
    IsCompact (closure (fourierEnergyBall w B)) := by
  classical
  refine isCompact_iff_totallyBounded_isComplete.2
    ⟨totallyBounded_closure.2 (Metric.totallyBounded_iff.2 ?_), isClosed_closure.isComplete⟩
  intro ε hε
  let δ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hB' : 0 < B + 1 := by linarith
  let A := (B + 1) / δ ^ 2
  let s := (hsub A).toFinset
  let trunc := fun f : I → ℂ => ∑ i ∈ s, lp.single 2 i (f i)
  let boxed := (univ : Set I).pi (fun _ => Metric.closedBall (0 : ℂ) 1)
  have hc : IsCompact (trunc '' boxed) := by
    refine (isCompact_univ_pi (fun _ => isCompact_closedBall (0 : ℂ) 1)).image ?_
    refine continuous_finset_sum _ (fun i _ => ?_)
    exact (lp.isometry_single (p := (2 : ℝ≥0∞)) i).continuous.comp (continuous_apply i)
  obtain ⟨t, _, ht, hcover⟩ := hc.finite_cover_balls hδ
  refine ⟨t, ht, ?_⟩
  intro f hf
  have hf' : ‖f‖ ≤ 1 ∧ ∀ a : Finset I, (∑ i ∈ a, w i * ‖f i‖ ^ 2) ≤ B := hf
  have hbox : (⇑f : I → ℂ) ∈ boxed := by
    intro i _
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (lp.norm_apply_le_norm (p := (2 : ℝ≥0∞)) (by norm_num) f i).trans hf'.1
  have htail : ‖f - trunc f‖ ≤ δ := by
    refine lp.norm_le_of_forall_sum_le hp hδ.le ?_
    intro a
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hterm (i : I) : ‖(f - trunc f) i‖ ^ 2 ≤ (δ ^ 2 / (B + 1)) * (w i * ‖f i‖ ^ 2) := by
      have hmode : (trunc f) i = if i ∈ s then f i else 0 := by
        simp [trunc, lp.coeFn_sum, lp.coeFn_single, Finset.sum_pi_single]
      rw [lp.coeFn_sub, Pi.sub_apply, hmode]
      by_cases hi : i ∈ s
      · simp only [if_pos hi, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
        exact mul_nonneg (div_nonneg (sq_nonneg _) hB'.le)
          (mul_nonneg (hw i) (sq_nonneg _))
      · simp only [if_neg hi, sub_zero]
        have hiA : A ≤ w i := le_of_not_ge (by simpa [s] using hi)
        have hwδ : B + 1 ≤ w i * δ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hδ)).1 hiA
        have hcoef : 1 ≤ w i * δ ^ 2 / (B + 1) := (le_div_iff₀ hB').2 (by simpa using hwδ)
        calc
          ‖f i‖ ^ 2 ≤ (w i * δ ^ 2 / (B + 1)) * ‖f i‖ ^ 2 := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖f i‖)
          _ = (δ ^ 2 / (B + 1)) * (w i * ‖f i‖ ^ 2) := by ring
    calc
      (∑ i ∈ a, ‖(f - trunc f) i‖ ^ 2) ≤
          ∑ i ∈ a, (δ ^ 2 / (B + 1)) * (w i * ‖f i‖ ^ 2) :=
        Finset.sum_le_sum (fun i _ => hterm i)
      _ = (δ ^ 2 / (B + 1)) * (∑ i ∈ a, w i * ‖f i‖ ^ 2) := by rw [Finset.mul_sum]
      _ ≤ (δ ^ 2 / (B + 1)) * (B + 1) :=
        mul_le_mul_of_nonneg_left ((hf'.2 a).trans (by linarith)) (by positivity)
      _ = δ ^ 2 := div_mul_cancel₀ _ hB'.ne'
  obtain ⟨y, hy, hclose⟩ := mem_iUnion₂.1 (hcover ⟨f, hbox, rfl⟩)
  refine mem_iUnion₂.2 ⟨y, hy, ?_⟩
  have htri := dist_triangle f (trunc f) y
  rw [Metric.mem_ball] at hclose ⊢
  have hnear : dist f (trunc f) ≤ δ := by simpa only [dist_eq_norm] using htail
  dsimp [δ] at *
  linarith

end FourierCompactness

/-- Reciprocal indices of any fixed nondegenerate two-dimensional lattice
have finite kinetic sublevels, once the lower bound from the reciprocal
basis matrix is supplied. -/
theorem finite_sublevels_2d (w : ℤ × ℤ → ℝ) {c : ℝ} (hc : 0 < c)
    (hlower : ∀ z, c * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ≤ w z)
    (A : ℝ) : {z | w z ≤ A}.Finite := by
  let B := A / c
  obtain ⟨n, hn⟩ := exists_nat_gt (|B| + 1)
  have h1 : 1 ≤ (n : ℝ) := by linarith [abs_nonneg B]
  have hb : B < (n : ℝ) := by linarith [le_abs_self B]
  let box := Set.Icc (-(n : ℤ)) (n : ℤ)
  refine ((Set.finite_Icc (-(n : ℤ)) (n : ℤ)).prod
    (Set.finite_Icc (-(n : ℤ)) (n : ℤ))).subset ?_
  intro z hz
  have hw : ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ≤ B := by
    exact (le_div_iff₀ hc).2 (by simpa only [mul_comm] using (hlower z).trans hz)
  have bound (x : ℤ) (hx : (x : ℝ) ^ 2 ≤ B) : x ∈ box := by
    have hx' : |(x : ℝ)| ≤ (n : ℝ) := by
      by_contra! h
      have hsq : (n : ℝ) ^ 2 ≤ (x : ℝ) ^ 2 := by
        rw [← sq_abs (x : ℝ)]
        exact (sq_le_sq₀ (by positivity) (abs_nonneg _)).2 h.le
      nlinarith only [hsq, hx, hb, mul_nonneg (show 0 ≤ (n : ℝ) by positivity)
        (sub_nonneg.2 h1)]
    have hl := (abs_le.1 hx').1
    have hr := (abs_le.1 hx').2
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
  exact ⟨bound z.1 (by linarith [sq_nonneg (z.2 : ℝ)]),
    bound z.2 (by linarith [sq_nonneg (z.1 : ℝ)])⟩

section WaveDensity

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
local instance instVariationalProfilesLpOne : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
local instance instVariationalProfilesLpTwo2 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance instVariationalProfilesHolderTwo : ENNReal.HolderConjugate 2 2 :=
  ENNReal.HolderConjugate.of_toReal (by
    simpa only [ENNReal.toReal_ofNat] using Real.HolderConjugate.two_two)

private def densityBilinear : Lp ℂ 2 ν →L[ℝ] Lp ℂ 2 ν →L[ℝ] Lp ℝ 1 ν :=
  (innerSL ℝ (E := ℂ)).holderL ν 2 2 1

/-- The physical probability density `|u|²` as an element of L¹. -/
def waveDensity (u : Lp ℂ 2 ν) : Lp ℝ 1 ν := densityBilinear ν u u

theorem waveDensity_ae (u : Lp ℂ 2 ν) :
    waveDensity ν u =ᵐ[ν] (fun r => ‖u r‖ ^ 2) := by
  change ((innerSL ℝ (E := ℂ)).holder 1 u u : Lp ℝ 1 ν) =ᵐ[ν] _
  filter_upwards [(innerSL ℝ (E := ℂ)).coeFn_holder (r := 1) u u] with r hr
  exact hr.trans (real_inner_self_eq_norm_sq (u r))

theorem waveDensity_continuous : Continuous (waveDensity ν) :=
  (densityBilinear ν).continuous.clm_apply continuous_id

theorem waveDensity_norm_le (u : Lp ℂ 2 ν) : ‖waveDensity ν u‖ ≤ ‖u‖ ^ 2 := by
  have hB : ‖densityBilinear ν‖ ≤ 1 := by
    unfold densityBilinear
    exact (ContinuousLinearMap.norm_holderL_le (innerSL ℝ (E := ℂ))).trans (norm_innerSL_le ℝ)
  calc
    ‖waveDensity ν u‖ ≤ ‖densityBilinear ν‖ * ‖u‖ * ‖u‖ :=
      (densityBilinear ν).le_opNorm₂ u u
    _ ≤ 1 * ‖u‖ * ‖u‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (norm_nonneg _)) (norm_nonneg _)
    _ = ‖u‖ ^ 2 := by rw [one_mul, pow_two]

end WaveDensity

/-- Common Rayleigh–Ritz trial spaces. Each state type describes the unit
vectors of one trial subspace. The application uses a family restricted by a
uniform kinetic bound, which retains the low spectral subspaces. -/
structure TrialData (K E : Type*) [PseudoMetricSpace K] [NormedAddCommGroup E] (N : ℕ) where
  Family : Fin N → Type
  State : (i : Fin N) → Family i → Type
  family_nonempty : ∀ i, Nonempty (Family i)
  state_nonempty : ∀ i T, Nonempty (State i T)
  density : (i : Fin N) → (T : Family i) → State i T → E
  densitySet : Set E
  compact_densitySet : IsCompact densitySet
  density_mem : ∀ i T u, density i T u ∈ densitySet
  density_norm_le_one : ∀ i T u, ‖density i T u‖ ≤ 1
  kinetic : (i : Fin N) → (T : Family i) → State i T → K → ℝ
  kineticBound : ℝ
  kinetic_bdd : ∀ i T u k, |kinetic i T u k| ≤ kineticBound
  momentumLip : ℝ≥0
  kinetic_diff_le : ∀ i T u k q,
    |kinetic i T u k - kinetic i T u q| ≤ momentumLip * dist k q

namespace TrialData

variable {K : Type*} [PseudoMetricSpace K] {N : ℕ} (D : TrialData K E N)

/-- The energy of a normalized trial state. -/
def energy (V : WeakDual ℝ E) (i : Fin N) (T : D.Family i)
    (u : D.State i T) (k : K) : ℝ :=
  D.kinetic i T u k + V (D.density i T u)

private theorem energy_bdd (V : WeakDual ℝ E) (i : Fin N) (T : D.Family i)
    (u : D.State i T) (k : K) :
    |D.energy V i T u k| ≤ D.kineticBound + ‖WeakDual.toNormedDual V‖ := by
  have hv := (abs_apply_le V (D.density i T u)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (D.density_norm_le_one i T u))
  exact (abs_add _ _).trans (add_le_add (D.kinetic_bdd i T u k) hv)

private theorem energy_bddAbove (V : WeakDual ℝ E) (i : Fin N) (T : D.Family i)
    (k : K) : BddAbove (range fun u : D.State i T => D.energy V i T u k) := by
  refine ⟨D.kineticBound + ‖WeakDual.toNormedDual V‖, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact (le_abs_self _).trans (D.energy_bdd V i T u k)

/-- Supremum of the Rayleigh quotient on one trial subspace. -/
def upperEnergy (V : WeakDual ℝ E) (i : Fin N) (T : D.Family i) (k : K) : ℝ :=
  sSup (range fun u : D.State i T => D.energy V i T u k)

private theorem upperEnergy_bddBelow (V : WeakDual ℝ E) (i : Fin N) (k : K) :
    BddBelow (range fun T : D.Family i => D.upperEnergy V i T k) := by
  refine ⟨-(D.kineticBound + ‖WeakDual.toNormedDual V‖), ?_⟩
  rintro _ ⟨T, rfl⟩
  obtain ⟨u⟩ := D.state_nonempty i T
  exact (abs_le.1 (D.energy_bdd V i T u k)).1.trans
    (le_csSup (D.energy_bddAbove V i T k) (mem_range_self u))

/-- The variational band, defined by the continuum min-max formula. -/
def band (V : WeakDual ℝ E) (i : Fin N) (k : K) : ℝ :=
  sInf (range fun T : D.Family i => D.upperEnergy V i T k)

theorem band_le_add (V W : WeakDual ℝ E) (i : Fin N) (k q : K) (δ : ℝ)
    (h : ∀ T u, D.energy V i T u k ≤ D.energy W i T u q + δ) :
    D.band V i k ≤ D.band W i q + δ := by
  haveI := D.family_nonempty i
  refine inf_le_add (D.upperEnergy_bddBelow V i k) (fun T => ?_)
  haveI := D.state_nonempty i T
  exact sup_le_add (D.energy_bddAbove W i T q) (h T)

theorem band_dist_le_momentum (V : WeakDual ℝ E) (i : Fin N) (k q : K) :
    dist (D.band V i k) (D.band V i q) ≤ D.momentumLip * dist k q := by
  have bound (a b : K) :
      D.band V i a ≤ D.band V i b + D.momentumLip * dist a b := by
    apply D.band_le_add
    intro T u
    have h := (le_abs_self _).trans (D.kinetic_diff_le i T u a b)
    unfold energy
    linarith
  have h₁ := bound k q
  have h₂ := bound q k
  rw [dist_comm q k] at h₂
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

/-- The band is a continuous function of momentum on the whole zone. -/
def profile (V : WeakDual ℝ E) (i : Fin N) : C(K, ℝ) :=
  ⟨D.band V i, (show LipschitzWith D.momentumLip (D.band V i) from
    LipschitzWith.of_dist_le_mul (D.band_dist_le_momentum V i)).continuous⟩

theorem profile_continuousOn [CompactSpace K] {M : ℝ} (hM : 0 ≤ M) (i : Fin N) :
    ContinuousOn (fun V : WeakDual ℝ E => D.profile V i) (sourceBall E M) := by
  intro V hV
  refine Metric.continuousWithinAt_iff'.2 (fun ε hε => ?_)
  filter_upwards [eventually_uniform_pairing hM D.compact_densitySet hV
    (show 0 < ε / 2 by linarith)] with W hW
  have hband (k : K) : dist (D.band W i k) (D.band V i k) ≤ ε / 2 := by
    have h₁ : D.band W i k ≤ D.band V i k + ε / 2 := by
      apply D.band_le_add
      intro T u
      have h := (abs_lt.1 (hW _ (D.density_mem i T u))).2
      unfold energy
      linarith
    have h₂ : D.band V i k ≤ D.band W i k + ε / 2 := by
      apply D.band_le_add
      intro T u
      have h := (abs_lt.1 (hW _ (D.density_mem i T u))).1
      unfold energy
      linarith
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have hprofile : dist (D.profile W i) (D.profile V i) ≤ ε / 2 :=
    (ContinuousMap.dist_le (by linarith : 0 ≤ ε / 2)).2 hband
  exact hprofile.trans_lt (by linarith)

variable [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [IsFiniteMeasure μ]

local instance instVariationalProfilesLpTwo3 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Sum of squared L² distances, with no sampling of the momentum space. -/
def loss (target : Fin N → Lp ℝ 2 μ) (V : WeakDual ℝ E) : ℝ :=
  ∑ i, ‖ContinuousMap.toLp 2 μ ℝ (D.profile V i) - target i‖ ^ 2

theorem loss_eq_integral (target : Fin N → Lp ℝ 2 μ) (V : WeakDual ℝ E) :
    D.loss μ target V =
      ∑ i, ∫ k, (D.band V i k - target i k) ^ 2 ∂μ := by
  unfold loss
  refine Finset.sum_congr rfl (fun i _ => ?_)
  let err := ContinuousMap.toLp 2 μ ℝ (D.profile V i) - target i
  change ‖err‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 2 μ ℝ (D.profile V i)) (target i),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (D.profile V i)] with k hsub hval
  change err k = _ at hsub
  rw [hsub, Pi.sub_apply, hval]
  simp [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, profile, pow_two]

theorem loss_continuousOn {M : ℝ} (hM : 0 ≤ M) (target : Fin N → Lp ℝ 2 μ) :
    ContinuousOn (D.loss μ target) (sourceBall E M) := by
  unfold loss
  refine continuousOn_finset_sum _ ?_
  intro i _
  exact (((ContinuousMap.toLp 2 μ ℝ).continuous.comp_continuousOn
    (D.profile_continuousOn hM i)).sub continuousOn_const).norm.pow 2

/-- A best fit exists for finitely many whole-zone target bands. -/
theorem exists_best_fit {M : ℝ} (hM : 0 ≤ M) (target : Fin N → Lp ℝ 2 μ) :
    ∃ V ∈ sourceBall E M, ∀ W ∈ sourceBall E M, D.loss μ target V ≤ D.loss μ target W := by
  have hne : (sourceBall E M).Nonempty := by
    refine ⟨0, mem_sourceBall.2 ?_⟩
    simpa only [map_zero, norm_zero] using hM
  obtain ⟨V, hV, hmin⟩ := (sourceBall_compact (E := E) M).exists_isMinOn
    hne (D.loss_continuousOn μ hM target)
  exact ⟨V, hV, fun W hW => hmin hW⟩

end TrialData

/-- Data for a Fourier realization of trial spaces. The real-space synthesis
is a linear isometry. The density filter may be the identity or a contraction
given by convolution with a normalized positive kernel. -/
structure FourierTrialData (K Ω I : Type*) [PseudoMetricSpace K] [MeasurableSpace Ω]
    (ν : Measure Ω) (N : ℕ) where
  synthesize : lp (fun _ : I => ℂ) 2 →ₗᵢ[ℝ] Lp ℂ 2 ν
  filter : Lp ℝ 1 ν →L[ℝ] Lp ℝ 1 ν
  filter_norm_le : ∀ d, ‖filter d‖ ≤ ‖d‖
  weights : I → ℝ
  weights_nonneg : ∀ i, 0 ≤ weights i
  weights_finite : ∀ A : ℝ, {i | weights i ≤ A}.Finite
  coefficientBound : ℝ
  coefficientBound_nonneg : 0 ≤ coefficientBound
  Family : Fin N → Type
  State : (i : Fin N) → Family i → Type
  family_nonempty : ∀ i, Nonempty (Family i)
  state_nonempty : ∀ i T, Nonempty (State i T)
  coeff : (i : Fin N) → (T : Family i) → State i T → lp (fun _ : I => ℂ) 2
  coeff_mem : ∀ i T u, coeff i T u ∈ fourierEnergyBall weights coefficientBound
  kinetic : (i : Fin N) → (T : Family i) → State i T → K → ℝ
  kineticBound : ℝ
  kinetic_bdd : ∀ i T u k, |kinetic i T u k| ≤ kineticBound
  momentumLip : ℝ≥0
  kinetic_diff_le : ∀ i T u k q,
    |kinetic i T u k - kinetic i T u q| ≤ momentumLip * dist k q

namespace FourierTrialData

variable {K Ω I : Type*} [PseudoMetricSpace K] [MeasurableSpace Ω] {ν : Measure Ω}
  {N : ℕ} (F : FourierTrialData K Ω I ν N)

private def densityFromCoeffs (coeff : lp (fun _ : I => ℂ) 2) : Lp ℝ 1 ν :=
  F.filter (waveDensity ν (F.synthesize coeff))

local instance instVariationalProfilesLpOne2 : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
local instance instVariationalProfilesLpTwo4 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Fourier compactness gives the compact density set required by the
general existence theorem. -/
def toTrialData : TrialData K (Lp ℝ 1 ν) N where
  Family := F.Family
  State := F.State
  family_nonempty := F.family_nonempty
  state_nonempty := F.state_nonempty
  density := fun i T u => F.densityFromCoeffs (F.coeff i T u)
  densitySet := F.densityFromCoeffs '' closure (fourierEnergyBall F.weights F.coefficientBound)
  compact_densitySet :=
    (fourierEnergyBall_compactClosure F.weights F.coefficientBound F.coefficientBound_nonneg
      F.weights_nonneg F.weights_finite).image
      (F.filter.continuous.comp ((waveDensity_continuous ν).comp F.synthesize.continuous))
  density_mem := fun i T u => mem_image_of_mem _ (subset_closure (F.coeff_mem i T u))
  density_norm_le_one := by
    intro i T u
    let c := F.coeff i T u
    have hnorm : ‖c‖ ≤ 1 := (F.coeff_mem i T u).1
    calc
      ‖F.densityFromCoeffs c‖ ≤ ‖waveDensity ν (F.synthesize c)‖ := F.filter_norm_le _
      _ ≤ ‖F.synthesize c‖ ^ 2 := waveDensity_norm_le ν _
      _ = ‖c‖ ^ 2 := by rw [F.synthesize.norm_map]
      _ ≤ 1 := by nlinarith only [hnorm, norm_nonneg c]
  kinetic := F.kinetic
  kineticBound := F.kineticBound
  kinetic_bdd := F.kinetic_bdd
  momentumLip := F.momentumLip
  kinetic_diff_le := F.kinetic_diff_le

/-- Existence with concrete L² wavefunctions and L¹ densities. No compactness
of the densities needs to be supplied by the caller. -/
theorem exists_best_fit [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] {M : ℝ} (hM : 0 ≤ M)
    (target : Fin N → Lp ℝ 2 μ) :
    ∃ V ∈ sourceBall (Lp ℝ 1 ν) M, ∀ W ∈ sourceBall (Lp ℝ 1 ν) M,
      F.toTrialData.loss μ target V ≤ F.toTrialData.loss μ target W :=
  F.toTrialData.exists_best_fit μ hM target

/-- The same minimizer statement with the integral objective written out. -/
theorem exists_best_fit_integral [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] {M : ℝ} (hM : 0 ≤ M)
    (target : Fin N → Lp ℝ 2 μ) :
    ∃ V ∈ sourceBall (Lp ℝ 1 ν) M, ∀ W ∈ sourceBall (Lp ℝ 1 ν) M,
      (∑ i, ∫ k, (F.toTrialData.band V i k - target i k) ^ 2 ∂μ) ≤
        ∑ i, ∫ k, (F.toTrialData.band W i k - target i k) ^ 2 ∂μ := by
  obtain ⟨V, hV, hbest⟩ := F.exists_best_fit μ hM target
  refine ⟨V, hV, fun W hW => ?_⟩
  simpa only [F.toTrialData.loss_eq_integral μ target] using hbest W hW

end FourierTrialData

end BlochApprox

#print axioms BlochApprox.eventually_uniform_pairing
#print axioms BlochApprox.minmax_restrict_kinetic
#print axioms BlochApprox.fourierEnergyBall_compactClosure
#print axioms BlochApprox.finite_sublevels_2d
#print axioms BlochApprox.waveDensity_continuous
#print axioms BlochApprox.TrialData.band_le_add
#print axioms BlochApprox.TrialData.loss_eq_integral
#print axioms BlochApprox.TrialData.exists_best_fit
#print axioms BlochApprox.FourierTrialData.exists_best_fit
#print axioms BlochApprox.FourierTrialData.exists_best_fit_integral
