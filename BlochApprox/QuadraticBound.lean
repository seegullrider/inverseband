import BlochApprox.GaussianProfiles
import BlochApprox.SineKernel

/-! The actual amplitude-constrained Jackson competitor and its spectral error. -/

open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section

namespace BlochApprox.Harmonics

local instance instQuadraticBoundPositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instQuadraticBoundLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

namespace SineKernel

def law (p : ℕ) : Measure UnitCircle :=
  circleMeasure.withDensity (fun x => ENNReal.ofReal (density p x))

instance law_probability (p : ℕ) : IsProbabilityMeasure (law p) := by
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      ((continuous_density p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall (density_nonneg p)), normalized, ENNReal.ofReal_one]

theorem law_moment (p : ℕ) (n : ℤ) :
    ∫ x, fourier n x ∂law p = (weight p n : ℂ) := by
  rw [law, integral_withDensity_eq_integral_toReal_smul
    (continuous_density p).measurable.ennreal_ofReal (Eventually.of_forall fun _ =>
      ENNReal.ofReal_lt_top), ← even_weight, ← moment]
  simp only [ENNReal.toReal_ofReal (density_nonneg p _), Complex.real_smul, neg_neg, mul_comm]

def sineApprox {M : ℝ} (p : ℕ) (U : BoundedCellSource M) : BoundedCellSource M :=
  ⟨cellAverage ((law p).prod (law p)) U.value,
    cellAverage_measurable _ _ U.measurable_value, cellAverage_bound _ _ U.cap⟩

theorem approx_coeff {M : ℝ} (p : ℕ) (U : BoundedCellSource M) (m : ℤ × ℤ) :
    cellCoeff (sineApprox p U).value m = (multiplier p m : ℂ) * cellCoeff U.value m := by
  unfold sineApprox
  dsimp only
  rw [cellCoeff_average _ _ U.measurable_value U.cap]
  unfold cellCharacter multiplier
  rw [integral_prod_mul (fun x => fourier m.1 x) (fun x => fourier m.2 x),
    law_moment, law_moment, Complex.ofReal_mul]

theorem approx_mem {M : ℝ} (p : ℕ) (U : BoundedCellSource M) :
    sineApprox p U ∈ boundedCutoff p := by
  intro m hm
  rw [approx_coeff, multiplier_outside hm, Complex.ofReal_zero, zero_mul]

theorem gaussian_second_moment (B : Momentum ≃L[ℝ] Momentum) {β : ℝ} (hβ : 0 < β) :
    Summable (fun m => gaussianWeight B β m * radiusSq m) := by
  have h := gaussianWeight_first_moment B (show 0 < β/2 by positivity)
  have hp (m : ℤ × ℤ) : 0 ≤ gaussianWeight B (β / 2) m * indexSize m :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (abs_nonneg _) (abs_nonneg _))
  apply (sq_summable_of_nonneg h hp).of_nonneg_of_le
  · intro m
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  intro m
  have he : gaussianWeight B (β/2) m ^ 2 = gaussianWeight B β m := by
    unfold gaussianWeight
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [mul_pow, he]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  unfold radiusSq indexSize
  rw [add_sq, sq_abs, sq_abs]
  linarith [mul_nonneg (abs_nonneg (m.1 : ℝ)) (abs_nonneg (m.2 : ℝ))]

def momentNorm (a : ℤ × ℤ → ℝ) : ℝ :=
  Real.sqrt (∑' m, (a m * radiusSq m) ^ 2)

theorem momentNorm_le {a : ℤ × ℤ → ℝ} (ha : ∀ m, 0 ≤ a m)
    (hs : Summable (fun m => a m * radiusSq m)) :
    momentNorm a ≤ ∑' m, a m * radiusSq m := by
  let d := fun m => a m * radiusSq m
  have hd (m) : 0 ≤ d m := mul_nonneg (ha m) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hsq : (∑' m, d m ^ 2) ≤ (∑' m, d m) ^ 2 := by
    rw [pow_two, ← tsum_mul_right]
    apply (sq_summable_of_nonneg hs hd).tsum_le_tsum _ (hs.mul_right _)
    intro m
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (hs.le_tsum m (fun j _ => hd j)) (hd m)
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (tsum_nonneg hd))

theorem field_bound {M : ℝ} (hM : 0 ≤ M) (U : BoundedCellSource M) (p : ℕ)
    {a : ℤ × ℤ → ℝ} (ha : ∀ m, 0 ≤ a m) (hs : Summable a)
    (hs2 : Summable (fun m => a m * radiusSq m)) :
    ‖smoothedField a (sineApprox p U).dual - smoothedField a U.dual‖ ≤
      M * (factor p * momentNorm a) := by
  have hc (m) : dualCellCoeff (sineApprox p U).dual m =
      (multiplier p m : ℂ) * dualCellCoeff U.dual m := by
    simp only [BoundedCellSource.dual, dualCellCoeff_eq_cellCoeff, approx_coeff]
  refine (smoothedField_multiplier_parseval a ha hs hM (U.dual_mem hM)
    ((sineApprox p U).dual_mem hM) _ (multiplier_mem p) hc).trans ?_
  apply mul_le_mul_of_nonneg_left _ hM
  have hf : 0 ≤ factor p := by unfold factor; positivity
  have hd (m) : 0 ≤ a m * radiusSq m := mul_nonneg (ha m) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hh := (sq_summable_of_nonneg hs2 hd).mul_left (factor p ^ 2)
  have hle (m) : (a m * (1 - multiplier p m)) ^ 2 ≤ factor p ^ 2 * (a m * radiusSq m) ^ 2 := by
    rw [← mul_pow, mul_left_comm]
    exact pow_le_pow_left₀ (mul_nonneg (ha m) (sub_nonneg.2 (multiplier_mem p m).2))
      (mul_le_mul_of_nonneg_left (multiplier_defect p m) (ha m)) 2
  have ht := (hh.of_nonneg_of_le (fun m => sq_nonneg _) hle).tsum_le_tsum hle hh
  rw [tsum_mul_left] at ht
  refine (Real.sqrt_le_sqrt ht).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hf, momentNorm]

end SineKernel

open SineKernel

section Zone

variable {M : ℝ} {N : ℕ} (B : Momentum ≃L[ℝ] Momentum) (c : ℝ)
  (target : Fin N → Lp ℝ 2 (brillouinMeasure B))

/-- A comparison for *every* admissible input. No simplicity of the bands is required. -/
theorem firstZone_sine_comparison (hc : 0 < c) (hM : 0 ≤ M) (hN : 0 < N)
    {σ : ℝ} (hσ : 0 < σ) (U : BoundedCellSource M) (p : ℕ) :
    let Rms := firstZoneGaussianRms B c target (M := M) hσ
    let a := gaussianWeight B (σ ^ 2 / 2)
    |Rms (sineApprox p U) - Rms U| ≤ M * (factor p * momentNorm a) := by
  dsimp only
  let μ := brillouinMeasure B
  letI := brillouinMeasure_probability B
  let k : BrillouinZone B → Momentum := Subtype.val
  let a := gaussianWeight B (σ ^ 2 / 2)
  have hβ : 0 < σ ^ 2 / 2 := by positivity
  let Rms := fun V => spectralBandRms μ (reciprocalVector B) c k target (effectiveDual a V)
  have ha (m) : 0 ≤ a m := (Real.exp_pos _).le
  have hs := gaussianWeight_summable B hβ
  obtain ⟨R, hR, hnorm⟩ := firstBrillouinZone_bounded B
  have hk (q : BrillouinZone B) : ‖k q‖ ≤ R := hnorm q.val q.property
  have hLip (q q' : BrillouinZone B) : ‖k q - k q'‖ ≤ dist q q' :=
    (dist_eq_norm q.val q'.val).symm.le
  let cap := M * ∑' m, a m
  have hcap : 0 ≤ cap := mul_nonneg hM (tsum_nonneg ha)
  let D := (concreteBlochTrialData (reciprocalVector B) (M := cap) hc hR
    k hk hLip N (reciprocal_finite_sublevels B)).toTrialData
  have hRms (X) (hX : X ∈ sourceBall CellDensity M) :
      Rms X = bandRms μ (D.profile (effectiveDual a X)) target := by
    rw [show Rms X = _ from planar_spectralRms_eq_full μ target B k hc (effectiveDual a X)]
    exact (concreteRms_eq_full (reciprocalVector B) hc hR hcap k hk hLip
      (reciprocal_finite_sublevels B) μ target (effectiveDual a X)
      (effectiveDual_mem hM a ha hs X hX)).symm
  have he (Y : BoundedCellSource M) :
      firstZoneGaussianRms B c target hσ Y = bandRms μ (D.profile (effectiveDual a Y.dual)) target := by
    unfold firstZoneGaussianRms firstZoneRms
    rw [boundedGaussian_dual]
    exact hRms Y.dual (Y.dual_mem hM)
  rw [he, he]
  have hb := field_bound hM U p ha hs (gaussian_second_moment B hβ)
  apply bandRms_change_le μ hN _ _ target ((norm_nonneg _).trans hb)
  intro i q
  apply band_le_uniform_energy D
  intro j T ψ r
  unfold TrialData.energy
  rw [add_sub_add_left_eq_sub]
  exact (effectiveDual_pairing_diff_le a _ _ _ (D.density_norm_le_one j T ψ)).trans hb

/-- Explicit quadratic source-cutoff rate, including the smaller Parseval constant.
The continuous Hamiltonian and the full first-zone measure are unchanged. -/
theorem firstZone_gaussian_quadratic (hc : 0 < c) (hM : 0 ≤ M) (hN : 0 < N)
    {σ : ℝ} (hσ : 0 < σ) :
    let Rms := firstZoneGaussianRms B c target (M := M) hσ
    let a := gaussianWeight B (σ ^ 2 / 2)
    ∃ U : BoundedCellSource M, ∃ W : ℕ → BoundedCellSource M,
      IsMinOn Rms univ U ∧
      (∀ p, W p ∈ boundedCutoff p ∧ IsMinOn Rms (boundedCutoff p) (W p)) ∧
      (∀ p, 0 ≤ Rms (W p) - Rms U ∧
        Rms (W p) - Rms U ≤ M * Real.pi ^ 2 * momentNorm a / (2 * ((p : ℝ) + 2) ^ 2) ∧
        M * Real.pi ^ 2 * momentNorm a / (2 * ((p : ℝ) + 2) ^ 2) ≤
          M * Real.pi ^ 2 * (∑' m, a m * radiusSq m) / (2 * ((p : ℝ) + 2) ^ 2)) ∧
      Antitone (fun p => Rms (W p)) ∧ Tendsto (fun p => Rms (W p)) atTop (𝓝 (Rms U)) := by
  obtain ⟨U, W, hu, hw, hg, hm, ht⟩ := firstZone_gaussian_approximation B c target hc hM hN hσ
  refine ⟨U, W, hu, hw, fun p => ⟨(hg p).1, ?_, ?_⟩, hm, ht⟩
  · have h := firstZone_sine_comparison B c target hc hM hN hσ U p
    refine (sub_le_sub_right ((hw p).2 (approx_mem p U)) _).trans ?_
    refine ((le_abs_self _).trans h).trans_eq ?_
    unfold factor
    ring
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left
      (momentNorm_le (fun _ => (Real.exp_pos _).le) (gaussian_second_moment B (by positivity)))
      (by positivity)

end Zone
end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.SineKernel.approx_mem
#print axioms BlochApprox.Harmonics.SineKernel.gaussian_second_moment
#print axioms BlochApprox.Harmonics.SineKernel.field_bound
#print axioms BlochApprox.Harmonics.firstZone_sine_comparison
#print axioms BlochApprox.Harmonics.firstZone_gaussian_quadratic
