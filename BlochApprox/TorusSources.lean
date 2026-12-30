import BlochApprox.BoundedSources
import BlochApprox.FejerMultipliers

/-! Real bounded torus sources and their full Gaussian-effective potential. -/

open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ENNReal

noncomputable section

namespace BlochApprox.Harmonics

local instance instTorusSourcesLpOne : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
local instance instTorusSourcesLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev CellDensity := Lp ℝ 1 cellMeasure
abbrev CellSource := WeakDual ℝ CellDensity

def cellMode (m : ℤ × ℤ) : C(Cell, ℂ) :=
  ⟨cellCharacter m, cellCharacter_continuous m⟩

theorem cellMode_norm_le (m : ℤ × ℤ) : ‖cellMode m‖ ≤ 1 :=
  (ContinuousMap.norm_le _ zero_le_one).2 (fun x => (cellCharacter_norm m x).le)

def realPart (f : C(Cell, ℂ)) : C(Cell, ℝ) :=
  ⟨fun x => (f x).re, Complex.continuous_re.comp f.continuous⟩

def imagPart (f : C(Cell, ℂ)) : C(Cell, ℝ) :=
  ⟨fun x => (f x).im, Complex.continuous_im.comp f.continuous⟩

/-- A Fourier mode is the evaluation of the weak-star source on two
explicit real L¹ test functions. -/
def dualCellCoeff (V : CellSource) (m : ℤ × ℤ) : ℂ :=
  ⟨V (ContinuousMap.toLp 1 cellMeasure ℝ (realPart (cellMode (-m)))),
    V (ContinuousMap.toLp 1 cellMeasure ℝ (imagPart (cellMode (-m))))⟩

theorem dualCellCoeff_continuous (m : ℤ × ℤ) : Continuous (fun V => dualCellCoeff V m) := by
  have hRe : Continuous (fun V : CellSource => (↑(dualCellCoeff V m).re : ℂ)) :=
    Complex.continuous_ofReal.comp (WeakDual.eval_continuous _)
  have hIm : Continuous (fun V : CellSource => (↑(dualCellCoeff V m).im : ℂ)) :=
    Complex.continuous_ofReal.comp (WeakDual.eval_continuous _)
  simpa only [Complex.re_add_im] using hRe.add (hIm.mul continuous_const :
    Continuous (fun V : CellSource => (↑(dualCellCoeff V m).im : ℂ) * Complex.I))

theorem dualCellCoeff_eq_cellCoeff (U : Cell → ℝ) (hU : Measurable U)
    {M : ℝ} (hcap : ∀ x, ‖U x‖ ≤ M) (m : ℤ × ℤ) :
    dualCellCoeff (boundedSourceWeakDual cellMeasure U hU hcap) m = cellCoeff U m := by
  let f := cellMode (-m)
  have hf : Integrable (fun x => f x * (U x : ℂ)) cellMeasure := by
    apply (integrable_const M).mono'
      (f.continuous.measurable.mul (Complex.continuous_ofReal.measurable.comp hU)).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      simp only [norm_mul, f, cellMode, ContinuousMap.coe_mk,
        cellCharacter_norm, one_mul, Function.comp_apply, Complex.norm_real]
      exact hcap x
  have hre := integral_re hf
  have him := integral_im hf
  apply Complex.ext
  · change (boundedSourceWeakDual cellMeasure U hU hcap)
      (ContinuousMap.toLp 1 cellMeasure ℝ (realPart f)) = (cellCoeff U m).re
    rw [boundedSourceWeakDual_apply]
    change (∫ x, U x * (ContinuousMap.toLp 1 cellMeasure ℝ (realPart f)) x ∂cellMeasure) =
      (∫ x, f x * (U x : ℂ) ∂cellMeasure).re
    change (∫ x, (f x * (U x : ℂ)).re ∂cellMeasure) =
      (∫ x, f x * (U x : ℂ) ∂cellMeasure).re at hre
    rw [← hre]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) cellMeasure (realPart f)] with x hx
    rw [hx]
    simp [realPart, Complex.mul_re, mul_comm]
  · change (boundedSourceWeakDual cellMeasure U hU hcap)
      (ContinuousMap.toLp 1 cellMeasure ℝ (imagPart f)) = (cellCoeff U m).im
    rw [boundedSourceWeakDual_apply]
    change (∫ x, U x * (ContinuousMap.toLp 1 cellMeasure ℝ (imagPart f)) x ∂cellMeasure) =
      (∫ x, f x * (U x : ℂ) ∂cellMeasure).im
    change (∫ x, (f x * (U x : ℂ)).im ∂cellMeasure) =
      (∫ x, f x * (U x : ℂ) ∂cellMeasure).im at him
    rw [← him]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) cellMeasure (imagPart f)] with x hx
    rw [hx]
    simp [imagPart, Complex.mul_im, mul_comm]

theorem dualCellCoeff_norm_le {M : ℝ} (hM : 0 ≤ M) (V : CellSource)
    (hV : V ∈ sourceBall CellDensity M) (m : ℤ × ℤ) : ‖dualCellCoeff V m‖ ≤ M := by
  obtain ⟨U, hU, hcap, rfl⟩ := weakSource_exists_bounded_representative cellMeasure hM V hV
  rw [dualCellCoeff_eq_cellCoeff]
  exact cellCoeff_norm_le U hcap m

theorem dualCellCoeff_fejer {M : ℝ} (hM : 0 ≤ M) (p : ℕ) (V : CellSource)
    (hV : V ∈ sourceBall CellDensity M) :
    ∃ W ∈ sourceBall CellDensity M,
      ∀ m, dualCellCoeff W m = (fejerWeight p m : ℂ) * dualCellCoeff V m := by
  obtain ⟨U, hU, hcap, rfl⟩ := weakSource_exists_bounded_representative cellMeasure hM V hV
  let U' := fejerAverage p U
  have hU' := fejerAverage_measurable p U hU
  have hcap' (x : Cell) : ‖U' x‖ ≤ M :=
    fejer_average_bound p U M hU.aestronglyMeasurable (Eventually.of_forall hcap) x
  refine ⟨boundedSourceWeakDual cellMeasure U' hU' hcap',
    boundedSourceWeakDual_mem cellMeasure U' hU' hcap' hM, fun m => ?_⟩
  rw [dualCellCoeff_eq_cellCoeff, dualCellCoeff_eq_cellCoeff]
  exact cellCoeff_fejerAverage p U hU hcap m

def smoothedField (a : ℤ × ℤ → ℝ) (V : CellSource) : C(Cell, ℂ) :=
  synthesis a cellMode (dualCellCoeff V)

def effectivePotential (a : ℤ × ℤ → ℝ) (V : CellSource) : C(Cell, ℝ) :=
  realPart (smoothedField a V)

def effectiveDual (a : ℤ × ℤ → ℝ) (V : CellSource) : CellSource :=
  boundedSourceWeakDual cellMeasure (effectivePotential a V)
    (effectivePotential a V).continuous.measurable
    ((effectivePotential a V).norm_coe_le_norm)

theorem effectiveDual_mem {M : ℝ} (hM : 0 ≤ M) (a : ℤ × ℤ → ℝ)
    (ha : ∀ m, 0 ≤ a m) (hs : Summable a) (V : CellSource) (hV : V ∈ sourceBall CellDensity M) :
    effectiveDual a V ∈ sourceBall CellDensity (M * ∑' m, a m) := by
  have hterm (m : ℤ × ℤ) : ‖term a cellMode (dualCellCoeff V) m‖ ≤ M * a m := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hM (ha m))).2
    intro x
    change ‖((a m : ℂ) * dualCellCoeff V m) * cellCharacter m x‖ ≤ _
    rw [norm_mul, norm_mul, cellCharacter_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (ha m), mul_comm M]
    exact mul_le_mul_of_nonneg_left (dualCellCoeff_norm_le hM V hV m) (ha m)
  have hsum := (hs.mul_left M).of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  have hfield : ‖smoothedField a V‖ ≤ M * ∑' m, a m := by
    rw [smoothedField, synthesis, ← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hterm (hs.mul_left M))
  have hpot : ‖effectivePotential a V‖ ≤ ‖smoothedField a V‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => by
      change ‖(smoothedField a V x).re‖ ≤ _
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans ((smoothedField a V).norm_coe_le_norm x)
  rw [mem_sourceBall]
  exact (mem_sourceBall.1 (boundedSourceWeakDual_mem cellMeasure (effectivePotential a V)
    (effectivePotential a V).continuous.measurable (effectivePotential a V).norm_coe_le_norm
    (norm_nonneg _))).trans (hpot.trans hfield)

theorem effectiveDual_pairing_diff_le (a : ℤ × ℤ → ℝ) (V W : CellSource)
    (d : CellDensity) (hd : ‖d‖ ≤ 1) :
    |effectiveDual a V d - effectiveDual a W d| ≤ ‖smoothedField a V - smoothedField a W‖ := by
  rw [effectiveDual, effectiveDual, boundedSourceWeakDual_apply, boundedSourceWeakDual_apply]
  have hi (U : C(Cell, ℝ)) : Integrable (fun x => U x * d x) cellMeasure := by
    apply ((L1.integrable_coeFn d).norm.const_mul ‖U‖).mono'
      (U.continuous.measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable d))
    exact Eventually.of_forall fun x => by
      change ‖U x * d x‖ ≤ ‖U‖ * ‖d x‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (U.norm_coe_le_norm x) (norm_nonneg _)
  rw [← integral_sub (hi _) (hi _), ← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le
    ((L1.integrable_coeFn d).norm.const_mul ‖smoothedField a V - smoothedField a W‖)
    (show ∀ᵐ x ∂cellMeasure,
      ‖effectivePotential a V x * d x - effectivePotential a W x * d x‖ ≤
        ‖smoothedField a V - smoothedField a W‖ * ‖d x‖ from
      Eventually.of_forall fun x => by
        rw [← sub_mul, norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        change ‖((smoothedField a V - smoothedField a W) x).re‖ ≤ _
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans
          ((smoothedField a V - smoothedField a W).norm_coe_le_norm x))
  rw [integral_const_mul, ← L1.norm_eq_integral_norm] at h
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) hd)

section Fitting

variable {K : Type*} [PseudoMetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {N : ℕ}

theorem exists_torus_bandRms_optima_fejer_gap (hN : 0 < N) (D : TrialData K CellDensity N)
    (μ : Measure K) [IsProbabilityMeasure μ] (target : Fin N → Lp ℝ 2 μ)
    {M : ℝ} (hM : 0 ≤ M) (a : ℤ × ℤ → ℝ) (ha : ∀ m, 0 ≤ a m) (hs : Summable a)
    (p : ℕ) :
    ∃ V ∈ sourceBall CellDensity M,
      ∃ W ∈ finiteSources dualCellCoeff (sourceBall CellDensity M) p,
        IsMinOn (fun q => bandRms μ (D.profile (effectiveDual a q)) target)
          (sourceBall CellDensity M) V ∧
        IsMinOn (fun q => bandRms μ (D.profile (effectiveDual a q)) target)
          (finiteSources dualCellCoeff (sourceBall CellDensity M) p) W ∧
        0 ≤ bandRms μ (D.profile (effectiveDual a W)) target -
          bandRms μ (D.profile (effectiveDual a V)) target ∧
        bandRms μ (D.profile (effectiveDual a W)) target -
          bandRms μ (D.profile (effectiveDual a V)) target ≤ fejerError a M p := by
  apply exists_bandRms_optima_fejer_gap hN D μ target (effectiveDual a)
    (sourceBall_compact M) _ dualCellCoeff dualCellCoeff_continuous a cellMode M ha hs
    cellMode_norm_le (dualCellCoeff_norm_le hM) _ p (dualCellCoeff_fejer hM p)
  · exact ⟨0, mem_sourceBall.2 (by simpa only [map_zero, norm_zero] using hM)⟩
  · intro V _ W _ i T u k
    unfold TrialData.energy
    rw [add_sub_add_left_eq_sub]
    exact effectiveDual_pairing_diff_le a V W _ (D.density_norm_le_one i T u)

end Fitting

end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.dualCellCoeff_fejer
#print axioms BlochApprox.Harmonics.exists_torus_bandRms_optima_fejer_gap
