import BlochApprox.ResponseBase

/-! A bounded source with prescribed mean deficit and a nonzero harmonic. -/

open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ENNReal

noncomputable section
namespace BlochApprox.Harmonics.Response

local instance instCosineTestPositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instCosineTestLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem char_zero_mean {m : ℤ × ℤ} (hm : m ≠ 0) :
    (∫ x, cellCharacter m x ∂cellMeasure) = 0 := by
  have h (j : ℤ) : (∫ x, fourier j x ∂circleMeasure) = if 0 = j then (1 : ℂ) else 0 := by
    have ho := orthonormal_iff_ite.1 (orthonormal_fourier (T := (1 : ℝ))) 0 j
    rw [ContinuousMap.inner_toLp] at ho
    simpa only [fourier_zero, map_one, mul_one] using ho
  unfold cellCharacter
  rw [integral_prod_mul (fourier m.1) (fourier m.2), h, h]
  by_cases h₁ : 0 = m.1
  · have h₂ : ¬ 0 = m.2 := fun h₂ => hm (Prod.ext h₁.symm h₂.symm)
    rw [if_neg h₂, mul_zero]
  · rw [if_neg h₁, zero_mul]

private theorem char_integrable (m : ℤ × ℤ) : Integrable (cellCharacter m) cellMeasure :=
  (cellCharacter_continuous m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem coeff_cos {m : ℤ × ℤ} (hm : m ≠ 0) (r : ℝ) :
    cellCoeff (fun x => r * (1 + (cellCharacter m x).re)) m = (r : ℂ) / 2 := by
  have he (x) : cellCharacter (-m) x * ((r * (1 + (cellCharacter m x).re) : ℝ) : ℂ) =
      (r:ℂ) * (cellCharacter (-m) x + (1 + cellCharacter (-m + -m) x)/2) := by
    rw [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.re_eq_add_conj,
      cellCharacter_conj, cellCharacter_add_index]
    have ho : cellCharacter (-m) x * cellCharacter m x = 1 := by
      rw [← cellCharacter_add_index, neg_add_cancel, cellCharacter_zero_index]
    linear_combination (r:ℂ)/2 * ho
  have h2 : -m + -m ≠ 0 := by
    intro h
    have a : -m.1 + -m.1 = 0 := congrArg Prod.fst h
    have b : -m.2 + -m.2 = 0 := congrArg Prod.snd h
    exact hm (Prod.ext (by change m.1 = 0; omega) (by change m.2 = 0; omega))
  unfold cellCoeff
  simp_rw [he]
  have hi : Integrable (fun x => (1 + cellCharacter (-m + -m) x) / 2) cellMeasure :=
    ((integrable_const (1:ℂ)).add (char_integrable _)).div_const _
  rw [integral_const_mul, integral_add (char_integrable _) hi,
    char_zero_mean (neg_ne_zero.mpr hm), integral_div,
    integral_add (integrable_const _) (char_integrable _), char_zero_mean h2]
  simp [div_eq_mul_inv]

theorem cosine_test (B : Momentum ≃L[ℝ] Momentum) (σ : ℝ) {M : ℝ} (_hM : 0 < M)
    (n : Grid) (hn : n ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ d t : ℝ, 0 < d → 0 < t → d*t ≤ M →
      ∃ U : BoundedCellSource M, mass U / d = t ∧ a*t ≤ ‖field B σ d U n‖ := by
  let m : ℤ × ℤ := (n 0, n 1)
  have hm : m ≠ 0 := by
    intro hr
    apply hn
    funext i
    fin_cases i
    · exact congrArg Prod.fst hr
    · exact congrArg Prod.snd hr
  let a := gaussianWeight B (σ^2/2) m
  have ha : 0 < a := Real.exp_pos _
  have hb : a ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
  refine ⟨a/2, by positivity, by linarith, ?_⟩
  intro d t hd ht hdt
  let f := fun x => d*t * (1 + (cellCharacter m x).re)
  have hf : Continuous f := continuous_const.mul
    (continuous_const.add (Complex.continuous_re.comp (cellCharacter_continuous m)))
  have hc (x) : ‖M - f x‖ ≤ M := by
    have h := Complex.abs_re_le_norm (cellCharacter m x)
    rw [cellCharacter_norm, abs_le] at h
    rw [Real.norm_eq_abs, abs_le]
    have hp : 0 ≤ d*t := by positivity
    dsimp [f]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h.1 hp, mul_le_mul_of_nonneg_left h.2 hp]
  let U : BoundedCellSource M := ⟨fun x => M - f x, (continuous_const.sub hf).measurable, hc⟩
  have hu : (fun x => M - U.value x) = f := by
    funext x
    exact sub_sub_cancel M (f x)
  refine ⟨U, ?_, ?_⟩
  · have hr : (∫ x, (cellCharacter m x).re ∂cellMeasure) = 0 := by
      have he := integral_re (char_integrable m)
      rw [char_zero_mean hm] at he
      exact he
    have hir : Integrable (fun x => (cellCharacter m x).re) cellMeasure :=
      (char_integrable m).re
    unfold mass
    rw [hu]
    unfold f
    rw [integral_const_mul, integral_add (integrable_const _) hir, hr]
    simp [mul_div_cancel_left₀ _ hd.ne']
  · unfold field
    rw [hu, coeff_cos hm]
    change a / 2 * t ≤ ‖(a:ℂ) * ((↑(d*t) : ℂ) / 2) / d‖
    rw [norm_div, norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg hd.le]
    exact le_of_eq (by field_simp; ring)

end BlochApprox.Harmonics.Response

#print axioms BlochApprox.Harmonics.Response.cosine_test
