import BlochApprox.TorusSourceLimits

/-! Pointwise convolution by a probability kernel and its torus Fourier coefficients. -/

open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

noncomputable section

namespace BlochApprox.Harmonics

local instance instCellConvolutionPositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instCellConvolutionLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem cellCharacter_add_index (m n : ℤ × ℤ) (x : Cell) :
    cellCharacter (m + n) x = cellCharacter m x * cellCharacter n x := by
  simp only [cellCharacter, Prod.fst_add, Prod.snd_add, fourier_add,
    ContinuousMap.mul_apply]
  ring

theorem cellCharacter_zero_index (x : Cell) : cellCharacter 0 x = 1 := by
  simp [cellCharacter, fourier_zero]

theorem cellCharacter_conj (n : ℤ × ℤ) (x : Cell) :
    conj (cellCharacter n x) = cellCharacter (-n) x := by
  simp only [cellCharacter, Prod.fst_neg, Prod.snd_neg, fourier_neg, map_mul]

theorem cellCoeff_conj (U : Cell → ℝ) (n : ℤ × ℤ) :
    conj (cellCoeff U n) = cellCoeff U (-n) := by
  simp only [cellCoeff, ← integral_conj, map_mul, Complex.conj_ofReal, cellCharacter_conj,
    neg_neg]

private def continuousCoeff (m : ℤ × ℤ) : C(Cell, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, cellCharacter (-m) x * f x ∂cellMeasure
      map_add' := fun f g => by
        simp only [ContinuousMap.add_apply, mul_add]
        exact integral_add
          (((cellCharacter_continuous _).mul f.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (((cellCharacter_continuous _).mul g.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul]
        simp_rw [mul_left_comm (cellCharacter (-m) _) c, integral_const_mul] }
    1 (fun f => by
      have h := norm_integral_le_of_norm_le_const (C := ‖f‖) (μ := cellMeasure)
        (f := fun x => cellCharacter (-m) x * f x) (Eventually.of_forall fun x => by
          simpa only [norm_mul, cellCharacter_norm, one_mul] using f.norm_coe_le_norm x)
      simpa only [measureReal_univ_eq_one, mul_one, one_mul] using h)

private theorem continuousCoeff_apply (m : ℤ × ℤ) (f : C(Cell, ℂ)) :
    continuousCoeff m f = ∫ x, cellCharacter (-m) x * f x ∂cellMeasure := rfl

private theorem continuousCoeff_mode (m n : ℤ × ℤ) :
    continuousCoeff m (cellMode n) = if m = n then (1 : ℂ) else 0 := by
  have h (i j : ℤ) : (∫ x, fourier (-i) x * fourier j x ∂circleMeasure) =
      if i = j then (1 : ℂ) else 0 := by
    have horth := orthonormal_iff_ite.1 (orthonormal_fourier (T := (1 : ℝ))) i j
    rw [ContinuousMap.inner_toLp] at horth
    simp_rw [← fourier_neg] at horth
    simpa only [mul_comm (fourier (-i) _)] using horth
  rw [continuousCoeff_apply]
  change (∫ x, cellCharacter (-m) x * cellCharacter n x ∂cellMeasure) = _
  simp only [cellCharacter, Prod.fst_neg, Prod.snd_neg]
  have he (x : Cell) :
      fourier (-m.1) x.1 * fourier (-m.2) x.2 * (fourier n.1 x.1 * fourier n.2 x.2) =
      (fourier (-m.1) x.1 * fourier n.1 x.1) * (fourier (-m.2) x.2 * fourier n.2 x.2) := by
    ring
  simp_rw [he]
  rw [integral_prod_mul (fun x : UnitCircle => fourier (-m.1) x * fourier n.1 x)
    (fun x : UnitCircle => fourier (-m.2) x * fourier n.2 x), h, h]
  by_cases h₁ : m.1 = n.1 <;> by_cases h₂ : m.2 = n.2 <;>
    simp [Prod.ext_iff, h₁, h₂]

private theorem field_terms_summable {a : ℤ × ℤ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hs : Summable a) {M : ℝ} (hM : 0 ≤ M) {V : CellSource}
    (hV : V ∈ sourceBall CellDensity M) : Summable (term a cellMode (dualCellCoeff V)) := by
  have hb (n : ℤ × ℤ) : ‖term a cellMode (dualCellCoeff V) n‖ ≤ a n * M := by
    apply (ContinuousMap.norm_le _ (mul_nonneg (ha n) hM)).2
    intro x
    change ‖((a n : ℂ) * dualCellCoeff V n) * cellCharacter n x‖ ≤ a n * M
    rw [norm_mul, norm_mul, cellCharacter_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (ha n)]
    exact mul_le_mul_of_nonneg_left (dualCellCoeff_norm_le hM V hV n) (ha n)
  exact ((hs.mul_right M).of_nonneg_of_le (fun _ => norm_nonneg _) hb).of_norm

private theorem smoothedField_is_real {a : ℤ × ℤ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hs : Summable a) (heven : ∀ n, a (-n) = a n) {M : ℝ} (hM : 0 ≤ M)
    {V : CellSource} (hV : V ∈ sourceBall CellDensity M) (x : Cell) :
    (effectivePotential a V x : ℂ) = smoothedField a V x := by
  obtain ⟨U, hU, hcap, rfl⟩ := weakSource_exists_bounded_representative cellMeasure hM V hV
  let X := boundedSourceWeakDual cellMeasure U hU hcap
  let f := fun n => ((a n : ℂ) * dualCellCoeff X n) * cellCharacter n x
  have hsum := field_terms_summable ha hs hM hV
  have heval (f : C(Cell, ℂ)) : (ContinuousMap.evalCLM ℂ x) f = f x := rfl
  have hmap : smoothedField a X x = ∑' n, f n := by
    simpa only [heval] using (ContinuousMap.evalCLM ℂ x).map_tsum hsum
  have hfn (n : ℤ × ℤ) : conj (f n) = f (-n) := by
    simp only [f, X, map_mul, Complex.conj_ofReal, dualCellCoeff_eq_cellCoeff,
      cellCoeff_conj, cellCharacter_conj, heven]
  have hx : conj (smoothedField a X x) = smoothedField a X x := by
    rw [hmap]
    let J : ℂ ≃L[ℝ] ℂ := RCLike.conjCLE
    change J (∑' n, f n) = _
    rw [J.map_tsum]
    change (∑' n, conj (f n)) = ∑' n, f n
    simp_rw [hfn]
    exact (Equiv.neg (ℤ × ℤ)).tsum_eq f
  change ((smoothedField a X x).re : ℂ) = smoothedField a X x
  apply Complex.ext
  · rfl
  · have hi := congrArg Complex.im hx
    simp only [Complex.conj_im] at hi
    simpa only [Complex.ofReal_im] using (show 0 = (smoothedField a
      (boundedSourceWeakDual cellMeasure U hU hcap) x).im by linarith)

theorem effectiveDual_coeff {a : ℤ × ℤ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hs : Summable a) (heven : ∀ n, a (-n) = a n) {M : ℝ} (hM : 0 ≤ M)
    (V : CellSource) (hV : V ∈ sourceBall CellDensity M) (m : ℤ × ℤ) :
    dualCellCoeff (effectiveDual a V) m = (a m : ℂ) * dualCellCoeff V m := by
  unfold effectiveDual
  rw [dualCellCoeff_eq_cellCoeff, cellCoeff]
  simp_rw [smoothedField_is_real ha hs heven hM hV]
  rw [← continuousCoeff_apply, smoothedField, synthesis,
    (continuousCoeff m).map_tsum (field_terms_summable ha hs hM hV), tsum_eq_single m]
  · simp [term, continuousCoeff_mode]
  · intro n hn
    simp [term, continuousCoeff_mode, Ne.symm hn]

section ProbabilityKernel

variable (ν : Measure Cell) [IsProbabilityMeasure ν]

def cellAverage (U : Cell → ℝ) (x : Cell) : ℝ :=
  ∫ y, U (x + y) ∂ν

theorem cellAverage_measurable (U : Cell → ℝ) (hU : Measurable U) :
    Measurable (cellAverage ν U) :=
  (hU.comp (measurable_fst.add measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem cellAverage_bound (U : Cell → ℝ) {M : ℝ} (hcap : ∀ x, ‖U x‖ ≤ M) (x : Cell) :
    ‖cellAverage ν U x‖ ≤ M := by
  unfold cellAverage
  simpa only [measureReal_univ_eq_one, mul_one] using
    norm_integral_le_of_norm_le_const (μ := ν) (Eventually.of_forall fun y => hcap (x + y))

private theorem cell_translate_measurePreserving (y : Cell) :
    MeasurePreserving (fun x : Cell => x + y) cellMeasure cellMeasure :=
  (measurePreserving_add_right circleMeasure y.1).prod
    (measurePreserving_add_right circleMeasure y.2)

theorem cellCoeff_average (U : Cell → ℝ) (hU : Measurable U)
    {M : ℝ} (hcap : ∀ x, ‖U x‖ ≤ M) (m : ℤ × ℤ) :
    cellCoeff (cellAverage ν U) m = (∫ y, cellCharacter m y ∂ν) * cellCoeff U m := by
  let f : Cell × Cell → ℂ := fun z => cellCharacter (-m) z.1 * (U (z.1 + z.2) : ℂ)
  have hmeas : Measurable f :=
    ((cellCharacter_continuous _).measurable.comp measurable_fst).mul
      (Complex.continuous_ofReal.measurable.comp (hU.comp (measurable_fst.add measurable_snd)))
  have hint : Integrable f (cellMeasure.prod ν) :=
    (integrable_const M).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun z => by
      change ‖cellCharacter (-m) z.1 * (U (z.1 + z.2) : ℂ)‖ ≤ M
      rw [norm_mul, cellCharacter_norm, Complex.norm_real, one_mul]
      exact hcap _)
  have hshift (y : Cell) :
      (∫ x, f (x, y) ∂cellMeasure) = cellCharacter m y * cellCoeff U m := by
    have htr := (cell_translate_measurePreserving y).integral_comp
      (MeasurableEquiv.addRight y).measurableEmbedding
      (fun x => cellCharacter (-m) x * (U x : ℂ))
    unfold cellCoeff
    rw [← htr, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change _ = cellCharacter m y * (cellCharacter (-m) (x + y) * (U (x + y) : ℂ))
      have hy : cellCharacter m y * cellCharacter (-m) y = 1 := by
        rw [← cellCharacter_add_index, add_neg_cancel, cellCharacter_zero_index]
      simp only [f, cellCharacter_add]
      calc
        _ = (cellCharacter m y * cellCharacter (-m) y) *
            (cellCharacter (-m) x * (U (x + y) : ℂ)) := by rw [hy, one_mul]
        _ = _ := by ring
  calc
    cellCoeff (cellAverage ν U) m = ∫ x, (∫ y, f (x, y) ∂ν) ∂cellMeasure := by
      simp only [cellCoeff, cellAverage, ← integral_complex_ofReal, ← integral_const_mul, f]
    _ = ∫ y, (∫ x, f (x, y) ∂cellMeasure) ∂ν := by
      rw [← integral_prod f hint, integral_prod_symm f hint]
    _ = _ := by simp_rw [hshift, integral_mul_const]

theorem cellAverage_effectiveDual (a : ℤ × ℤ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hs : Summable a) (heven : ∀ n, a (-n) = a n)
    (hFourier : ∀ m, ∫ y, cellCharacter m y ∂ν = (a m : ℂ))
    (U : Cell → ℝ) (hU : Measurable U) {M : ℝ} (hcap : ∀ x, ‖U x‖ ≤ M) :
    let X := boundedSourceWeakDual cellMeasure U hU hcap
    boundedSourceWeakDual cellMeasure (cellAverage ν U) (cellAverage_measurable ν U hU)
      (cellAverage_bound ν U hcap) = effectiveDual a X := by
  dsimp only
  let X := boundedSourceWeakDual cellMeasure U hU hcap
  let W := boundedSourceWeakDual cellMeasure (cellAverage ν U) (cellAverage_measurable ν U hU)
    (cellAverage_bound ν U hcap)
  have hM : 0 ≤ M := (norm_nonneg (U 0)).trans (hcap 0)
  have hX := boundedSourceWeakDual_mem cellMeasure U hU hcap hM
  let L := max M (M * ∑' n, a n)
  have hL : 0 ≤ L := hM.trans (le_max_left _ _)
  have hW : W ∈ sourceBall CellDensity L :=
    mem_sourceBall.2 ((mem_sourceBall.1
      (boundedSourceWeakDual_mem cellMeasure _ _ _ hM)).trans (le_max_left _ _))
  have hE : effectiveDual a X ∈ sourceBall CellDensity L :=
    mem_sourceBall.2 ((mem_sourceBall.1 (effectiveDual_mem hM a ha hs X hX)).trans
      (le_max_right _ _))
  apply dualCellCoeff_injOn hL hW hE
  funext m
  change dualCellCoeff W m = dualCellCoeff (effectiveDual a X) m
  rw [effectiveDual_coeff ha hs heven hM X hX]
  simp only [W, X, dualCellCoeff_eq_cellCoeff, cellCoeff_average ν U hU hcap, hFourier]

end ProbabilityKernel

end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.effectiveDual_coeff
#print axioms BlochApprox.Harmonics.cellAverage_effectiveDual
