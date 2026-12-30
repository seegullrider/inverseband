import BlochApprox.ResponseBase

/-! Fourier estimates for the nonnegative deficit relative to a constant source. -/
open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section
namespace BlochApprox.Harmonics.Response

local instance instSlackFieldPositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instSlackFieldLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {M : ℝ}

theorem mass_nonneg (U : BoundedCellSource M) : 0 ≤ mass U :=
  integral_nonneg (fun x => sub_nonneg.mpr ((le_abs_self _).trans (U.cap x)))

theorem deficit_coeff_le (U : BoundedCellSource M) (j : ℤ × ℤ) :
    ‖cellCoeff (fun x => M - U.value x) j‖ ≤ mass U := by
  refine (norm_integral_le_integral_norm (f := fun x => cellCharacter (-j) x *
    ((M - U.value x : ℝ) : ℂ)) (μ := cellMeasure)).trans_eq ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change ‖cellCharacter (-j) x * ((M - U.value x : ℝ) : ℂ)‖ = M - U.value x
    rw [norm_mul, cellCharacter_norm, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr ((le_abs_self _).trans (U.cap x)))]

theorem weight_zero (B : Momentum ≃L[ℝ] Momentum) (β : ℝ) :
    gaussianWeight B β 0 = 1 := by
  change Real.exp (-β * ‖reciprocalVector B ![0, 0]‖ ^ 2) = 1
  have h : reciprocalVector B ![0, 0] = 0 := by
    unfold reciprocalVector
    rw [map_eq_zero_iff B B.injective]
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    ext i
    fin_cases i <;> simp
  rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, Real.exp_zero]

theorem field_zero (B : Momentum ≃L[ℝ] Momentum) (σ d : ℝ) (U : BoundedCellSource M) :
    field B σ d U 0 = (mass U : ℂ) / (d : ℂ) := by
  change (gaussianWeight B (σ^2/2) 0 : ℂ) * cellCoeff (fun x => M - U.value x) 0 / _ = _
  simp only [weight_zero, Complex.ofReal_one, one_mul, cellCoeff, neg_zero,
    cellCharacter_zero_index, mass, integral_complex_ofReal]

theorem field_neg (B : Momentum ≃L[ℝ] Momentum) (σ d : ℝ) (U : BoundedCellSource M)
    (i : Grid) : field B σ d U (-i) = conj (field B σ d U i) := by
  change (gaussianWeight B (σ^2/2) (-(i 0,i 1)) : ℂ) *
    cellCoeff (fun x => M - U.value x) (-(i 0,i 1)) / (d : ℂ) = _
  rw [gaussianWeight_even, ← cellCoeff_conj, field, map_div₀, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal]

def indexEquiv : Grid ≃ ℤ × ℤ where
  toFun m := (m 0, m 1)
  invFun m := ![m.1, m.2]
  left_inv m := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

theorem coeff_const (m : ℤ × ℤ) (R : ℝ) :
    cellCoeff (fun _ => R) m = if m = 0 then (R : ℂ) else 0 := by
  have h (i : ℤ) : (∫ x, fourier (-i) x ∂circleMeasure) =
      if i = 0 then (1 : ℂ) else 0 := by
    have horth := orthonormal_iff_ite.1 (orthonormal_fourier (T := (1 : ℝ))) i 0
    rw [ContinuousMap.inner_toLp] at horth
    simp_rw [← fourier_neg] at horth
    simpa only [fourier_zero, one_mul] using horth
  rw [cellCoeff, integral_mul_const]
  simp only [cellCharacter, Prod.fst_neg, Prod.snd_neg]
  rw [integral_prod_mul (fun x : UnitCircle => fourier (-m.1) x)
    (fun x : UnitCircle => fourier (-m.2) x), h, h]
  by_cases h₁ : m.1 = 0 <;> by_cases h₂ : m.2 = 0 <;> simp [Prod.ext_iff, h₁, h₂]

theorem coeff_deficit (U : BoundedCellSource M) (m : ℤ × ℤ) :
    cellCoeff (fun x => M - U.value x) m =
      (if m = 0 then (M : ℂ) else 0) - cellCoeff U.value m := by
  have hv : Integrable (fun x => cellCharacter (-m) x * (U.value x : ℂ)) cellMeasure := by
    apply (integrable_const M).mono' (((cellCharacter_continuous _).measurable.mul
      (Complex.continuous_ofReal.measurable.comp U.measurable_value)).aestronglyMeasurable)
    exact Eventually.of_forall fun x => by
      rw [norm_mul, cellCharacter_norm, one_mul, Function.comp_apply, Complex.norm_real]
      exact U.cap x
  rw [← coeff_const]
  simp only [cellCoeff, Complex.ofReal_sub, mul_sub]
  exact integral_sub (((cellCharacter_continuous _).mul continuous_const).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) hv

theorem field_eq (B : Momentum ≃L[ℝ] Momentum) (σ d : ℝ) (U : BoundedCellSource M)
    (i : Grid) : field B σ d U i = ((if i = 0 then (M:ℂ) else 0) -
      (gaussianWeight B (σ^2/2) (i 0,i 1) : ℂ) * cellCoeff U.value (i 0,i 1)) / (d:ℂ) := by
  rw [field, coeff_deficit, mul_sub]
  have h : (i 0, i 1) = (0 : ℤ × ℤ) ↔ i = 0 := by
    change indexEquiv i = indexEquiv 0 ↔ _
    exact indexEquiv.injective.eq_iff
  rw [if_congr h rfl rfl]
  by_cases hi : i = 0
  · rw [if_pos hi, hi]
    change ((gaussianWeight B (σ^2/2) 0 : ℂ) * (M:ℂ) - _) / _ = _
    rw [weight_zero, Complex.ofReal_one, one_mul]
  · rw [if_neg hi, mul_zero]

theorem field_norm (B : Momentum ≃L[ℝ] Momentum) (σ : ℝ) {d : ℝ}
    (hd : 0 < d) (U : BoundedCellSource M) (i : Grid) :
    ‖field B σ d U i‖ = gaussianWeight B (σ^2/2) (i 0,i 1) *
      ‖cellCoeff (fun x => M - U.value x) (i 0,i 1)‖ / d := by
  rw [field, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hd.le, Real.norm_of_nonneg (show 0 ≤ gaussianWeight _ _ _ from
      (Real.exp_pos _).le)]

theorem size_of_majorant {f : Seq} {g : Grid → ℝ} (hg : Summable g)
    {r : ℝ} (h : ∀ i, ‖f i‖ ≤ g i * r) : Size f ((∑' i, g i) * r) := by
  have hs := hg.mul_right r
  have hf := hs.of_nonneg_of_le (fun i => norm_nonneg _) h
  refine ⟨hf,(hf.tsum_le_tsum h hs).trans_eq ?_⟩
  exact tsum_mul_right

def weight (B : Momentum ≃L[ℝ] Momentum) (σ : ℝ) (i : Grid) :=
  gaussianWeight B (σ^2/2) (i 0, i 1)

theorem weight_sum (B : Momentum ≃L[ℝ] Momentum) {σ : ℝ} (hσ : 0 < σ) :
    Summable (weight B σ) :=
  indexEquiv.summable_iff.mpr (gaussianWeight_summable B (by positivity : 0 < σ^2/2))

theorem size_field (B : Momentum ≃L[ℝ] Momentum) {σ d : ℝ} (hσ : 0 < σ)
    (hd : 0 < d) (U : BoundedCellSource M) :
    Size (field B σ d U) ((∑' i, weight B σ i) * (mass U / d)) := by
  refine size_of_majorant (weight_sum B hσ) fun i => ?_
  rw [field_norm B σ hd, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (deficit_coeff_le U _) (Real.exp_pos _).le) hd.le

end BlochApprox.Harmonics.Response

#print axioms BlochApprox.Harmonics.Response.field_eq
#print axioms BlochApprox.Harmonics.Response.size_field
