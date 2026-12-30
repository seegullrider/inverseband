import BlochApprox.VariationalProfiles
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Infinite potential harmonics and their relation to inverse-band errors. -/

open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal NNReal

noncomputable section

namespace BlochApprox.Harmonics

private theorem int_abs_le_sq (j : ℤ) : |(j : ℝ)| ≤ (j : ℝ)^2 := by
  by_cases hj : j = 0
  · simp [hj]
  · have hnat : 1 ≤ j.natAbs := by
      have : j.natAbs ≠ 0 := by simpa using hj
      omega
    have h : (1 : ℝ) ≤ |(j : ℝ)| := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast hnat
    have hs := mul_nonneg (abs_nonneg (j : ℝ)) (sub_nonneg.2 h)
    nlinarith only [hs, sq_abs (j : ℝ)]

private theorem summable_exp_neg_int_abs {c : ℝ} (hc : 0 < c) :
    Summable (fun j : ℤ => Real.exp (-c * |(j : ℝ)|)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have h := Real.summable_exp_nat_mul_iff.2 (neg_neg_of_pos hc)
  constructor <;> convert h using 1 <;> ext n <;>
    simp [abs_of_nonneg (show 0 ≤ (n : ℝ) by positivity), mul_comm]

/-- Gaussian damping of all reciprocal modes of a nondegenerate planar
lattice is summable. The lower bound is the squared smallest singular value
of its reciprocal basis matrix. -/
theorem gaussian_summable_2d (squaredLength : ℤ × ℤ → ℝ) {β c : ℝ}
    (hβ : 0 < β) (hc : 0 < c)
    (hG : ∀ m, c * ((m.1 : ℝ)^2 + (m.2 : ℝ)^2) ≤ squaredLength m) :
    Summable (fun m => Real.exp (-β * squaredLength m)) := by
  let g := fun j : ℤ => Real.exp (-(β*c) * |(j : ℝ)|)
  have hg : Summable g := summable_exp_neg_int_abs (mul_pos hβ hc)
  refine (hg.mul_of_nonneg hg (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le)).of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_
  intro m
  change Real.exp (-β * squaredLength m) ≤
    Real.exp (-(β*c) * |(m.1 : ℝ)|) * Real.exp (-(β*c) * |(m.2 : ℝ)|)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h₀ := mul_le_mul_of_nonneg_left (hG m) hβ.le
  have h₁ := mul_le_mul_of_nonneg_left
    (add_le_add (int_abs_le_sq m.1) (int_abs_le_sq m.2)) (mul_pos hβ hc).le
  nlinarith only [h₀, h₁]

def indexSize (m : ℤ × ℤ) : ℝ := |(m.1 : ℝ)| + |(m.2 : ℝ)|

/-- Gaussian damping has a finite first moment on the reciprocal grid. -/
theorem gaussian_first_moment_summable (squaredLength : ℤ × ℤ → ℝ) {β c : ℝ}
    (hβ : 0 < β) (hc : 0 < c)
    (hG : ∀ m, c * ((m.1 : ℝ)^2 + (m.2 : ℝ)^2) ≤ squaredLength m) :
    Summable (fun m => Real.exp (-β * squaredLength m) * indexSize m) := by
  let B := (β / 2) * c
  have hB : 0 < B := mul_pos (by positivity) hc
  apply ((gaussian_summable_2d squaredLength (show 0 < β / 2 by positivity) hc hG).mul_right
    B⁻¹).of_nonneg_of_le
  · intro m
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg (abs_nonneg _) (abs_nonneg _))
  · intro m
    have hsize := add_le_add (int_abs_le_sq m.1) (int_abs_le_sq m.2)
    have hle : B * indexSize m ≤ (β / 2) * squaredLength m := by
      have h₁ := mul_le_mul_of_nonneg_left hsize hB.le
      have h₂ := mul_le_mul_of_nonneg_left (hG m) (show 0 ≤ β / 2 by positivity)
      dsimp [B, indexSize] at *
      nlinarith only [h₁, h₂]
    have he : indexSize m ≤ Real.exp ((β / 2) * squaredLength m) * B⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hB, mul_comm]
      exact hle.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    calc
      _ ≤ Real.exp (-β * squaredLength m) *
          (Real.exp ((β / 2) * squaredLength m) * B⁻¹) :=
        mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
      _ = _ := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring

section Series

variable {I F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Use F = C(Ω, ℂ), so the norm in these estimates is the uniform norm. -/
def term (a : I → ℝ) (φ : I → F) (u : I → ℂ) (i : I) : F :=
  ((a i : ℂ) * u i) • φ i

def synthesis (a : I → ℝ) (φ : I → F) (u : I → ℂ) : F :=
  ∑' i, term a φ u i

omit [CompleteSpace F] in
private theorem term_norm_le (a : I → ℝ) (φ : I → F) (u : I → ℂ)
    (ha : ∀ i, 0 ≤ a i) (hφ : ∀ i, ‖φ i‖ ≤ 1)
    (b : I → ℝ) (hu : ∀ i, ‖u i‖ ≤ b i) (i : I) :
    ‖term a φ u i‖ ≤ a i * b i := by
  rw [term, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha i)]
  exact (mul_le_of_le_one_right (mul_nonneg (ha i) (norm_nonneg _)) (hφ i)).trans
    (mul_le_mul_of_nonneg_left (hu i) (ha i))

omit [CompleteSpace F] in
private theorem term_norm_summable (a : I → ℝ) (φ : I → F) (u : I → ℂ) (M : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (hφ : ∀ i, ‖φ i‖ ≤ 1)
    (hu : ∀ i, ‖u i‖ ≤ M) :
    Summable (fun i => ‖term a φ u i‖) :=
  (hs.mul_right M).of_nonneg_of_le (fun _ => norm_nonneg _) (term_norm_le a φ u ha hφ _ hu)

/-- Uniform error of truncating a bounded source's effective-potential series. -/
theorem synthesis_tail_le (a : I → ℝ) (φ : I → F) (u : I → ℂ) (M : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (hφ : ∀ i, ‖φ i‖ ≤ 1)
    (hu : ∀ i, ‖u i‖ ≤ M) (s : Finset I) :
    ‖synthesis a φ u - ∑ i ∈ s, term a φ u i‖ ≤
      M * ∑' i : ↥((s : Set I)ᶜ), a i := by
  classical
  have h := term_norm_summable a φ u M ha hs hφ hu
  unfold synthesis
  rw [← h.of_norm.sum_add_tsum_subtype_compl s, add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm (h.subtype _)).trans ?_
  rw [← tsum_mul_left]
  exact (h.subtype _).tsum_le_tsum (fun i => by
    rw [mul_comm]
    exact term_norm_le a φ u ha hφ _ hu i) (((hs.subtype _).mul_left M))

/-- Coefficientwise continuity on a uniformly bounded source set implies
continuity of the whole smoothed potential in the sup norm. -/
theorem synthesis_continuousOn {P : Type*} [TopologicalSpace P]
    {S : Set P} (a : I → ℝ) (φ : I → F) (u : P → I → ℂ) (M : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (hφ : ∀ i, ‖φ i‖ ≤ 1)
    (hcoef : ∀ i, ContinuousOn (fun x => u x i) S)
    (hu : ∀ x ∈ S, ∀ i, ‖u x i‖ ≤ M) :
    ContinuousOn (fun x => synthesis a φ (u x)) S := by
  unfold synthesis
  refine continuousOn_tsum (fun i => ?_) (hs.mul_right M) ?_
  · exact (continuousOn_const.mul (hcoef i)).smul continuousOn_const
  · intro i x hx
    exact term_norm_le a φ (u x) ha hφ _ (hu x hx) i

/-- Multiplying each source coefficient by a weight in [0,1] changes the
whole potential by a uniform, summable weighted tail. -/
theorem synthesis_multiplier_error (a w : I → ℝ) (φ : I → F) (u : I → ℂ) {M : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (hφ : ∀ i, ‖φ i‖ ≤ 1)
    (hu : ∀ i, ‖u i‖ ≤ M) (hw : ∀ i, w i ∈ Icc (0 : ℝ) 1) :
    ‖synthesis a φ u - synthesis a φ (fun i => (w i : ℂ) * u i)‖ ≤
      M * ∑' i, a i * (1 - w i) := by
  have hwu (i : I) : ‖(w i : ℂ) * u i‖ ≤ M := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw i).2 |>.trans (hu i)
  have hdiff (i : I) : ‖term a φ u i - term a φ (fun j => (w j : ℂ) * u j) i‖ ≤
      M * (a i * (1 - w i)) := by
    have heq : term a φ u i - term a φ (fun j => (w j : ℂ) * u j) i =
        term (fun j => a j * (1 - w j)) φ u i := by
      simp only [term, ← sub_smul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
      congr 1
      ring
    rw [heq, mul_comm]
    exact term_norm_le _ φ u (fun j => mul_nonneg (ha j) (sub_nonneg.2 (hw j).2)) hφ _ hu i
  have hseries := (term_norm_summable a φ u M ha hs hφ hu).of_norm
  have hweighted := (term_norm_summable a φ _ M ha hs hφ hwu).of_norm
  have hmajor : Summable (fun i => a i * (1 - w i)) :=
    hs.of_nonneg_of_le (fun i => mul_nonneg (ha i) (sub_nonneg.2 (hw i).2))
      (fun i => mul_le_of_le_one_right (ha i) (sub_le_self _ (hw i).1))
  have hd := (hmajor.mul_left M).of_nonneg_of_le (fun _ => norm_nonneg _) hdiff
  unfold synthesis
  rw [← hseries.tsum_sub hweighted, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hd).trans (hd.tsum_le_tsum hdiff (hmajor.mul_left M))

end Series

section FejerWeights

def tent (p : ℕ) (m : ℤ) : ℝ :=
  max 0 (1 - |(m : ℝ)| / ((p : ℝ) + 1))

def fejerWeight (p : ℕ) (m : ℤ × ℤ) : ℝ := tent p m.1 * tent p m.2

theorem tent_mem_Icc (p : ℕ) (m : ℤ) : tent p m ∈ Icc (0 : ℝ) 1 := by
  unfold tent
  exact ⟨le_max_left _ _, max_le (by norm_num)
    (sub_le_self _ (div_nonneg (abs_nonneg _) (by positivity)))⟩

theorem fejerWeight_mem_Icc (p : ℕ) (m : ℤ × ℤ) : fejerWeight p m ∈ Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg (tent_mem_Icc p m.1).1 (tent_mem_Icc p m.2).1, ?_⟩
  simpa using (mul_le_mul (tent_mem_Icc p m.1).2 (tent_mem_Icc p m.2).2
    (tent_mem_Icc p m.2).1 (zero_le_one' ℝ))

theorem tent_eq_zero_of_lt_natAbs {p : ℕ} {m : ℤ} (h : p < m.natAbs) :
    tent p m = 0 := by
  have hm : (p : ℝ) + 1 ≤ |(m : ℝ)| := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast (show p + 1 ≤ m.natAbs by omega)
  unfold tent
  apply max_eq_left
  have hh : 1 ≤ |(m : ℝ)| / ((p : ℝ) + 1) :=
    (le_div_iff₀ (show 0 < (p : ℝ) + 1 by positivity)).2 (by simpa using hm)
  linarith

theorem fejerWeight_eq_zero_outside {p : ℕ} {m : ℤ × ℤ}
    (h : p < m.1.natAbs ∨ p < m.2.natAbs) : fejerWeight p m = 0 := by
  rcases h with h | h <;> simp [fejerWeight, tent_eq_zero_of_lt_natAbs h]

theorem tent_tendsto_one (m : ℤ) : Tendsto (fun p : ℕ => tent p m) atTop (𝓝 1) := by
  have htop : Tendsto (fun p : ℕ => (p : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun p : ℕ => |(m : ℝ)| / ((p : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := |(m : ℝ)|)).mul (tendsto_inv_atTop_zero.comp htop)
  simpa only [tent, sub_zero, max_eq_right zero_le_one] using
    (tendsto_const_nhds (x := (0 : ℝ))).max
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hz)

theorem fejerWeight_tendsto_one (m : ℤ × ℤ) :
    Tendsto (fun p : ℕ => fejerWeight p m) atTop (𝓝 1) := by
  simpa only [fejerWeight, mul_one] using (tent_tendsto_one m.1).mul (tent_tendsto_one m.2)

def fejerError (a : ℤ × ℤ → ℝ) (M : ℝ) (p : ℕ) : ℝ :=
  M * ∑' m, a m * (1 - fejerWeight p m)

/-- The finite-source optimum error bound tends to zero for any summable
nonnegative attenuation, in particular for two-dimensional Gaussian damping. -/
theorem fejerError_tendsto_zero (a : ℤ × ℤ → ℝ) (M : ℝ)
    (ha : ∀ m, 0 ≤ a m) (hs : Summable a) :
    Tendsto (fejerError a M) atTop (𝓝 0) := by
  have h : Tendsto (fun p : ℕ => ∑' m, a m * (1 - fejerWeight p m)) atTop (𝓝 0) := by
    have hm (m : ℤ × ℤ) :
        Tendsto (fun p : ℕ => a m * (1 - fejerWeight p m)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [sub_self, mul_zero] using (tendsto_const_nhds (x := a m)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (fejerWeight_tendsto_one m))
    have hb : ∀ᶠ p in (atTop : Filter ℕ), ∀ m,
        ‖a m * (1 - fejerWeight p m)‖ ≤ a m := Eventually.of_forall fun p m => by
      have hw := fejerWeight_mem_Icc p m
      rw [Real.norm_of_nonneg (mul_nonneg (ha m) (sub_nonneg.2 hw.2))]
      exact mul_le_of_le_one_right (ha m) (sub_le_self _ hw.1)
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hs hm hb
  simpa only [fejerError, mul_zero] using (tendsto_const_nhds (x := M)).mul h

theorem fejerError_le_first_moment (a : ℤ × ℤ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ m, 0 ≤ a m) (hs : Summable a)
    (hfirst : Summable (fun m => a m * indexSize m)) (p : ℕ) :
    fejerError a M p ≤ M * (∑' m, a m * indexSize m) / ((p : ℝ) + 1) := by
  rw [fejerError, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hM
  rw [div_eq_mul_inv, ← tsum_mul_right]
  apply (hs.of_nonneg_of_le
    (fun m => mul_nonneg (ha m) (sub_nonneg.2 (fejerWeight_mem_Icc p m).2))
    (fun m => mul_le_of_le_one_right (ha m) (sub_le_self _ (fejerWeight_mem_Icc p m).1))).tsum_le_tsum
    _ (hfirst.mul_right _)
  intro m
  rw [mul_assoc, ← div_eq_mul_inv, indexSize, add_div]
  apply mul_le_mul_of_nonneg_left _ (ha m)
  have h₁ := le_max_right 0 (1 - |(m.1 : ℝ)| / ((p : ℝ) + 1))
  have h₂ := le_max_right 0 (1 - |(m.2 : ℝ)| / ((p : ℝ) + 1))
  have h₃ := mul_nonneg (sub_nonneg.2 (tent_mem_Icc p m.1).2)
    (sub_nonneg.2 (tent_mem_Icc p m.2).2)
  change _ ≤ tent p m.1 at h₁
  change _ ≤ tent p m.2 at h₂
  unfold fejerWeight
  nlinarith only [h₁, h₂, h₃]

end FejerWeights

section BandAndRms

variable {K E : Type*} [PseudoMetricSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : ℕ} (D : TrialData K E N)

/-- A common uniform energy bound passes to every ordered variational band,
including at band crossings. -/
theorem band_le_uniform_energy (V W : WeakDual ℝ E) (δ : ℝ)
    (h : ∀ i T u k, |D.energy V i T u k - D.energy W i T u k| ≤ δ) :
    ∀ i k, |D.band V i k - D.band W i k| ≤ δ := by
  intro i k
  have h₁ := D.band_le_add V W i k k δ (fun T u => by
    have h' := (abs_le.1 (h i T u k)).2
    linarith)
  have h₂ := D.band_le_add W V i k k δ (fun T u => by
    have h' := (abs_le.1 (h i T u k)).1
    linarith)
  rw [abs_le]
  constructor <;> linarith

variable [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [IsProbabilityMeasure μ]

local instance instHarmonicBoundsLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private def residuals (b : Fin N → C(K, ℝ)) (target : Fin N → Lp ℝ 2 μ) :
    PiLp 2 (fun _ : Fin N => Lp ℝ 2 μ) :=
  (WithLp.equiv 2 _).symm fun i => ContinuousMap.toLp 2 μ ℝ (b i) - target i

/-- The physical multi-band RMS with normalized Brillouin-zone measure. -/
def bandRms (b : Fin N → C(K, ℝ)) (target : Fin N → Lp ℝ 2 μ) : ℝ :=
  ‖residuals μ b target‖ / Real.sqrt (N : ℝ)

theorem bandRms_eq (b : Fin N → C(K, ℝ)) (target : Fin N → Lp ℝ 2 μ) :
    bandRms μ b target =
      Real.sqrt (∑ i, ‖ContinuousMap.toLp 2 μ ℝ (b i) - target i‖ ^ 2) /
        Real.sqrt (N : ℝ) := by
  unfold bandRms
  rw [PiLp.norm_eq_of_L2]
  rfl

theorem bandRms_change_le (hN : 0 < N) (b b' : Fin N → C(K, ℝ))
    (target : Fin N → Lp ℝ 2 μ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i k, |b i k - b' i k| ≤ δ) :
    |bandRms μ b target - bandRms μ b' target| ≤ δ := by
  let C := (ContinuousMap.toLp 2 μ ℝ : C(K, ℝ) →L[ℝ] Lp ℝ 2 μ)
  have hC : ‖C‖ ≤ 1 := by
    have hmeasure : measureUnivNNReal μ = 1 :=
      by simp [measureUnivNNReal, measure_univ]
    simpa only [C, hmeasure, Real.one_rpow, NNReal.coe_one] using
      (ContinuousMap.toLp_norm_le (E := ℝ) (p := (2 : ℝ≥0∞)) (𝕜 := ℝ) μ)
  have coord (i : Fin N) : ‖(residuals μ b target - residuals μ b' target) i‖ ≤ δ := by
    have hsup : ‖b i - b' i‖ ≤ δ := by
      rw [← dist_eq_norm]
      exact (ContinuousMap.dist_le hδ).2 (fun k => by simpa only [Real.dist_eq] using h i k)
    change ‖C (b i) - target i - (C (b' i) - target i)‖ ≤ δ
    rw [sub_sub_sub_cancel_right, ← map_sub]
    exact (C.le_opNorm (b i - b' i)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hC).trans hsup)
  have hv : ‖residuals μ b target - residuals μ b' target‖ ≤ Real.sqrt (N : ℝ) * δ := by
    rw [PiLp.norm_eq_of_L2]
    calc
      _ ≤ Real.sqrt (∑ _i : Fin N, δ ^ 2) := by
        apply Real.sqrt_le_sqrt
        exact Finset.sum_le_sum (fun i _ => (sq_le_sq₀ (norm_nonneg _) hδ).2 (coord i))
      _ = Real.sqrt (N : ℝ) * δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hδ]
  have hden : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
  unfold bandRms
  rw [← sub_div, abs_div, abs_of_pos hden]
  apply (div_le_iff₀ hden).2
  rw [mul_comm δ]
  exact (abs_norm_sub_norm_le _ _).trans hv

end BandAndRms

section OptimalValues

variable {P : Type*} [TopologicalSpace P]

/-- Enforce exact absence of all coefficients outside a finite set. -/
def finiteSources (u : P → ℤ × ℤ → ℂ) (S : Set P) (p : ℕ) : Set P :=
  S ∩ {v | ∀ m : ℤ × ℤ, p < m.1.natAbs ∨ p < m.2.natAbs → u v m = 0}

theorem finiteSources_compact (u : P → ℤ × ℤ → ℂ) {S : Set P} (hS : IsCompact S)
    (hc : ∀ m, Continuous (fun v => u v m)) (p : ℕ) :
    IsCompact (finiteSources u S p) := by
  apply hS.inter_right
  simp only [setOf_forall]
  exact isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_eq (hc m) continuous_const

/-- Compare exact minima. The Fejér realization hypothesis says the
filtered coefficients are realized by a source in the same feasible set. -/
theorem exists_optima_fejer_gap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {S : Set P} (hS : IsCompact S) (hne : S.Nonempty)
    (u : P → ℤ × ℤ → ℂ) (hc : ∀ m, Continuous (fun v => u v m))
    (a : ℤ × ℤ → ℝ) (φ : ℤ × ℤ → F) (M : ℝ)
    (ha : ∀ m, 0 ≤ a m) (hs : Summable a) (hφ : ∀ m, ‖φ m‖ ≤ 1)
    (hub : ∀ v ∈ S, ∀ m, ‖u v m‖ ≤ M)
    (R : P → ℝ) (hR : ContinuousOn R S)
    (hlip : ∀ v ∈ S, ∀ w ∈ S,
      |R v - R w| ≤ ‖synthesis a φ (u v) - synthesis a φ (u w)‖)
    (p : ℕ)
    (hfejer : ∀ v ∈ S, ∃ w ∈ S, ∀ m, u w m = (fejerWeight p m : ℂ) * u v m) :
    ∃ v ∈ S, ∃ w ∈ finiteSources u S p,
      IsMinOn R S v ∧ IsMinOn R (finiteSources u S p) w ∧
        0 ≤ R w - R v ∧ R w - R v ≤ fejerError a M p := by
  obtain ⟨v, hv, hmin⟩ := hS.exists_isMinOn hne hR
  obtain ⟨wapp, hwapp, hweights⟩ := hfejer v hv
  have hfapp : wapp ∈ finiteSources u S p := by
    refine ⟨hwapp, fun m hm => ?_⟩
    rw [hweights, fejerWeight_eq_zero_outside hm, Complex.ofReal_zero, zero_mul]
  obtain ⟨w, hw, hwmin⟩ := (finiteSources_compact u hS hc p).exists_isMinOn
    ⟨wapp, hfapp⟩ (hR.mono (fun _ hx => hx.1))
  refine ⟨v, hv, w, hw, hmin, hwmin, sub_nonneg.2 (hmin hw.1), ?_⟩
  have happ := hlip wapp hwapp v hv
  have hcoef : u wapp = fun m => (fejerWeight p m : ℂ) * u v m := funext hweights
  rw [hcoef, norm_sub_rev] at happ
  have hb := synthesis_multiplier_error a (fejerWeight p) φ (u v) ha hs hφ
    (hub v hv) (fejerWeight_mem_Icc p)
  exact (sub_le_sub_right (hwmin hfapp) _).trans
    ((le_abs_self _).trans (happ.trans hb))

/-- Specialize the optimal-value bound to the whole-zone multi-band RMS.
The per-state energy condition is the usual normalized Rayleigh-quotient
bound for a change of scalar potential. -/
theorem exists_bandRms_optima_fejer_gap
    {K E F : Type*} [PseudoMetricSpace K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {N : ℕ} (hN : 0 < N) (D : TrialData K E N) (μ : Measure K) [IsProbabilityMeasure μ]
    (target : Fin N → Lp ℝ 2 μ) (V : P → WeakDual ℝ E)
    {S : Set P} (hS : IsCompact S) (hne : S.Nonempty)
    (u : P → ℤ × ℤ → ℂ) (hc : ∀ m, Continuous (fun v => u v m))
    (a : ℤ × ℤ → ℝ) (φ : ℤ × ℤ → F) (M : ℝ)
    (ha : ∀ m, 0 ≤ a m) (hs : Summable a) (hφ : ∀ m, ‖φ m‖ ≤ 1)
    (hub : ∀ v ∈ S, ∀ m, ‖u v m‖ ≤ M)
    (he : ∀ v ∈ S, ∀ w ∈ S, ∀ i T ψ k,
      |D.energy (V v) i T ψ k - D.energy (V w) i T ψ k| ≤
        ‖synthesis a φ (u v) - synthesis a φ (u w)‖)
    (p : ℕ)
    (hfejer : ∀ v ∈ S, ∃ w ∈ S, ∀ m, u w m = (fejerWeight p m : ℂ) * u v m) :
    ∃ v ∈ S, ∃ w ∈ finiteSources u S p,
      IsMinOn (fun q => bandRms μ (D.profile (V q)) target) S v ∧
      IsMinOn (fun q => bandRms μ (D.profile (V q)) target) (finiteSources u S p) w ∧
      0 ≤ bandRms μ (D.profile (V w)) target - bandRms μ (D.profile (V v)) target ∧
      bandRms μ (D.profile (V w)) target - bandRms μ (D.profile (V v)) target ≤
        fejerError a M p := by
  let R := fun q => bandRms μ (D.profile (V q)) target
  have hlip (v : P) (hv : v ∈ S) (w : P) (hw : w ∈ S) :
      |R v - R w| ≤ ‖synthesis a φ (u v) - synthesis a φ (u w)‖ :=
    bandRms_change_le μ hN _ _ target (norm_nonneg _)
      (band_le_uniform_energy D _ _ _ (he v hv w hw))
  have hsynth := synthesis_continuousOn a φ u M ha hs hφ
    (fun m => (hc m).continuousOn) hub
  have hR : ContinuousOn R S := by
    intro v hv
    refine Metric.continuousWithinAt_iff'.2 (fun ε hε => ?_)
    filter_upwards [(Metric.continuousWithinAt_iff'.1 (hsynth v hv)) ε hε,
      self_mem_nhdsWithin] with w hwε hw
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hwε
    exact (hlip w hw v hv).trans_lt hwε
  exact exists_optima_fejer_gap hS hne u hc a φ M ha hs hφ hub R hR hlip p hfejer

end OptimalValues

end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.gaussian_summable_2d
#print axioms BlochApprox.Harmonics.gaussian_first_moment_summable
#print axioms BlochApprox.Harmonics.synthesis_tail_le
#print axioms BlochApprox.Harmonics.synthesis_continuousOn
#print axioms BlochApprox.Harmonics.synthesis_multiplier_error
#print axioms BlochApprox.Harmonics.fejerError_tendsto_zero
#print axioms BlochApprox.Harmonics.fejerError_le_first_moment
#print axioms BlochApprox.Harmonics.band_le_uniform_energy
#print axioms BlochApprox.Harmonics.bandRms_change_le
#print axioms BlochApprox.Harmonics.exists_optima_fejer_gap
#print axioms BlochApprox.Harmonics.exists_bandRms_optima_fejer_gap
