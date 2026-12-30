import BlochApprox.CutoffAxis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A pair of admissible opposite perturbations obtained by translating a clipped source.
The shifted part is constant near both amplitude limits. -/

open MeasureTheory Set Filter
open scoped ENNReal ComplexConjugate BigOperators

noncomputable section
namespace BlochApprox.Harmonics.Slack

local instance instSlackShiftPositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instSlackShiftLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

open Bernstein

theorem chord (n : ℤ) (s : ℝ) :
    ‖fourier n (s : UnitCircle) - 1‖ = 2 * |Real.sin (Real.pi * s * n)| := by
  let a := Real.pi * s * (n : ℝ)
  have hf : fourier n (s : UnitCircle) = Complex.exp (((2*a : ℝ) : ℂ) * Complex.I) := by
    rw [fourier_coe_apply]
    dsimp [a]
    push_cast
    ring_nf
  rw [hf]
  change ‖Complex.exp (((2*a : ℝ) : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin a|
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I, Complex.normSq_one, map_one, mul_one,
    Complex.exp_ofReal_mul_I_re, mul_pow, sq_abs]
  nlinarith [Real.cos_two_mul a, Real.sin_sq_add_cos_sq a]

theorem chord_le (n : ℤ) (s : ℝ) :
    ‖fourier n (s : UnitCircle) - 1‖ ≤ 2 * Real.pi * |s| * |(n : ℝ)| := by
  rw [chord]
  refine (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
  ring

theorem chord_ge (n : ℤ) (s : ℝ) (h : |s| * |(n : ℝ)| ≤ 1/2) :
    4 * |s| * |(n : ℝ)| ≤ ‖fourier n (s : UnitCircle) - 1‖ := by
  have hx : |Real.pi * s * (n : ℝ)| ≤ Real.pi/2 := by
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, mul_assoc]
    linarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  rw [chord]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hx)
    (by norm_num : (0:ℝ) ≤ 2))
  rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
  rw [show 2 / Real.pi * (Real.pi * |s| * |(n : ℝ)|) = 2 * |s| * |(n : ℝ)| by
    rw [mul_assoc Real.pi, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero, mul_assoc]]
  exact le_of_eq (by ring)

def clip (M ε x : ℝ) : ℝ := max 0 (min (x - ε) (2*M - 2*ε))

theorem clip_spec {M ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) (hxM : x ≤ 2*M) :
    0 ≤ clip M ε x ∧ clip M ε x ≤ x ∧ x - clip M ε x ≤ 2*ε := by
  unfold clip
  refine ⟨le_max_left _ _, max_le hx ((min_le_left _ _).trans (by linarith)), ?_⟩
  have h : x - 2*ε ≤ min (x - ε) (2*M - 2*ε) := le_min (by linarith) (by linarith)
  linarith [h.trans (le_max_right 0 _)]

theorem clip_lip {M ε x y : ℝ} (h : ‖y - x‖ ≤ ε/2) :
    ‖clip M ε y - clip M ε x‖ ≤ ε/2 := by
  rw [Real.norm_eq_abs, abs_le] at h
  rw [Real.norm_eq_abs, abs_le]
  unfold clip
  have hε : 0 ≤ ε := by linarith
  have step {x y : ℝ} (hx : y - x ≤ ε/2) :
      max 0 (min (y - ε) (2*M - 2*ε)) - max 0 (min (x - ε) (2*M - 2*ε)) ≤ ε/2 := by
    rw [sub_le_iff_le_add, max_le_iff]
    refine ⟨by linarith [le_max_left 0 (min (x-ε) (2*M-2*ε))], ?_⟩
    have hh := le_max_right (0:ℝ) (min (x-ε) (2*M-2*ε))
    rcases le_total (x-ε) (2*M-2*ε) with h₁ | h₁
    · rw [min_eq_left h₁] at hh ⊢
      linarith [min_le_left (y-ε) (2*M-2*ε)]
    · rw [min_eq_right h₁] at hh ⊢
      linarith [min_le_right (y-ε) (2*M-2*ε)]
  exact ⟨by linarith [step (x := y) (y := x) (by linarith)], step h.2⟩

theorem clip_slack {M ε x y : ℝ} (hε : 0 < ε) (_hεM : ε ≤ M) (hx : ‖x‖ ≤ M)
    (hshift : ‖y - x‖ ≤ ε/2) :
    ‖clip M ε (M-y) - clip M ε (M-x)‖ ≤ M - ‖x‖ := by
  have h := clip_lip (M := M) (x := M-x) (y := M-y)
    (show ‖M - y - (M - x)‖ ≤ ε/2 by
      rw [show M - y - (M - x) = -(y-x) by ring, norm_neg]
      exact hshift)
  by_cases hgood : ε/2 ≤ M - ‖x‖
  · exact h.trans hgood
  rw [Real.norm_eq_abs, abs_le] at hshift
  rw [Real.norm_eq_abs, not_le] at hgood
  have he : clip M ε (M-y) = clip M ε (M-x) := by
    unfold clip
    rcases le_total 0 x with hp | hp
    · rw [abs_of_nonneg hp] at hgood
      rw [max_eq_left ((min_le_left _ _).trans (by linarith : M-y-ε ≤ 0)),
        max_eq_left ((min_le_left _ _).trans (by linarith : M-x-ε ≤ 0))]
    · rw [abs_of_nonpos hp] at hgood
      rw [min_eq_right (by linarith : 2*M-2*ε ≤ M-y-ε),
        min_eq_right (by linarith : 2*M-2*ε ≤ M-x-ε)]
  rw [he, sub_self, norm_zero]
  exact sub_nonneg.mpr hx

theorem coeff_sub (f g : C(Cell, ℝ)) (j : ℤ × ℤ) :
    cellCoeff (fun x => f x - g x) j = cellCoeff f j - cellCoeff g j := by
  have hint (a : C(Cell, ℝ)) : Integrable (fun x => cellCharacter (-j) x * (a x : ℂ)) cellMeasure :=
    ((cellCharacter_continuous _).mul
      (Complex.continuous_ofReal.comp a.continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  unfold cellCoeff
  simp only [Complex.ofReal_sub, mul_sub]
  exact integral_sub (hint f) (hint g)

theorem coeff_shift (f : C(Cell, ℝ)) (a : Cell) (j : ℤ × ℤ) :
    cellCoeff (fun x => f (x + a)) j = cellCharacter j a * cellCoeff f j := by
  have ht : MeasurePreserving (fun x : Cell => x + a) cellMeasure cellMeasure :=
    (measurePreserving_add_right circleMeasure a.1).prod
      (measurePreserving_add_right circleMeasure a.2)
  have htr := ht.integral_comp (MeasurableEquiv.addRight a).measurableEmbedding
    (fun x => cellCharacter (-j) x * (f x : ℂ))
  unfold cellCoeff
  rw [← htr, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change _ = cellCharacter j a * (cellCharacter (-j) (x + a) * (f (x + a) : ℂ))
    have hy : cellCharacter j a * cellCharacter (-j) a = 1 := by
      rw [← cellCharacter_add_index, add_neg_cancel, cellCharacter_zero_index]
    rw [cellCharacter_add]
    calc
      _ = (cellCharacter j a * cellCharacter (-j) a) *
          (cellCharacter (-j) x * (f (x + a) : ℂ)) := by rw [hy, one_mul]
      _ = _ := by ring

theorem perturb {M : ℝ} (V : C(Cell, ℝ)) (hV : ∀ x, ‖V x‖ ≤ M)
    (i : Bool) {s ε : ℝ} (hε : 0 < ε) (hεM : ε ≤ M)
    (hshift : ∀ x, ‖V (x + Bernstein.axis i (s : UnitCircle)) - V x‖ ≤ ε/2) :
    ∃ h : C(Cell, ℝ), (∀ x, ‖h x‖ ≤ M - ‖V x‖) ∧ cellCoeff h 0 = 0 ∧
      (∀ j, ‖cellCoeff h j‖ ≤ 2 * Real.pi * |s| * |(Bernstein.freq i j : ℝ)| *
        (∫ x, M - V x ∂cellMeasure)) ∧
      (∀ j, |s| * |(Bernstein.freq i j : ℝ)| ≤ 1/2 →
        4 * |s| * |(Bernstein.freq i j : ℝ)| *
        (‖cellCoeff (fun x => M - V x) j‖ - 2*ε) ≤ ‖cellCoeff h j‖) := by
  let a := axis i (s : UnitCircle)
  let X : C(Cell, ℝ) := ⟨fun x => M - V x, continuous_const.sub V.continuous⟩
  let Y : C(Cell, ℝ) := ⟨fun x => clip M ε (X x),
    continuous_const.max ((X.continuous.sub continuous_const).min continuous_const)⟩
  let Z : C(Cell, ℝ) := ⟨fun x => Y (x + a), Y.continuous.comp (continuous_id.add continuous_const)⟩
  let h : C(Cell, ℝ) := Z - Y
  have hs (x : Cell) : 0 ≤ Y x ∧ Y x ≤ X x ∧ X x - Y x ≤ 2*ε := by
    have hv := hV x
    rw [Real.norm_eq_abs, abs_le] at hv
    exact clip_spec (M := M) (x := M - V x) hε (by linarith) (by linarith)
  have hc (j : ℤ × ℤ) :
      cellCoeff h j = (fourier (freq i j) (s : UnitCircle) - 1) * cellCoeff Y j := by
    change cellCoeff (fun x => Z x - Y x) j = _
    rw [coeff_sub]
    change cellCoeff (fun x => Y (x+a)) j - _ = _
    rw [coeff_shift, sub_mul, one_mul, cellCharacter_axis]
  refine ⟨h, fun x => clip_slack hε hεM (hV x) (hshift x), ?_, ?_, ?_⟩
  · rw [hc, show freq i 0 = 0 by cases i <;> rfl, fourier_zero, sub_self, zero_mul]
  · intro j
    have hY : ‖cellCoeff Y j‖ ≤ ∫ x, M - V x ∂cellMeasure := by
      refine (norm_integral_le_integral_norm (f := fun x => cellCharacter (-j) x *
        (Y x : ℂ)) (μ := cellMeasure)).trans ?_
      simp only [norm_mul, cellCharacter_norm, Complex.norm_real, one_mul]
      have integ (f : C(Cell, ℝ)) : Integrable f cellMeasure :=
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      apply integral_mono (integ Y).norm (integ X)
      intro x
      change ‖Y x‖ ≤ X x
      rw [Real.norm_eq_abs, abs_of_nonneg (hs x).1]
      exact (hs x).2.1
    rw [hc, norm_mul]
    exact mul_le_mul (chord_le _ _) hY (norm_nonneg _) (by positivity)
  · intro j hj
    have hb : ‖cellCoeff X j‖ - 2*ε ≤ ‖cellCoeff Y j‖ := by
      have hdiff := cellCoeff_norm_le (fun x => X x - Y x) (M := 2*ε)
        (fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hs x).2.1)]
          exact (hs x).2.2) j
      rw [coeff_sub] at hdiff
      linarith [norm_sub_norm_le (cellCoeff X j) (cellCoeff Y j)]
    rw [hc, norm_mul]
    exact (mul_le_mul_of_nonneg_left hb (by positivity :
      0 ≤ 4 * |s| * |(freq i j : ℝ)|)).trans
        (mul_le_mul_of_nonneg_right (chord_ge _ _ hj) (norm_nonneg _))

end BlochApprox.Harmonics.Slack

#print axioms BlochApprox.Harmonics.Slack.perturb
