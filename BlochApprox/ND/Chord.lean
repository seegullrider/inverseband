import BlochApprox.ND.Tensor
import BlochApprox.ND.Regularity

/-! The quadratic shift estimate used by the positive approximation kernel. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

noncomputable section
namespace BlochApprox.ND

variable {d : ℕ} {H M : ℝ}

local instance chord_positive : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

theorem small_lift (t : UnitAddCircle) : ∃ s : ℝ, ↑s = t ∧ s^2 ≤ defect1 t := by
  have ht : t ∈ (QuotientAddGroup.mk : ℝ → UnitAddCircle) '' Icc (-(1:ℝ)/2) (-1/2+1) := by
    rw [AddCircle.coe_image_Icc_eq]
    exact mem_univ _
  obtain ⟨s,hs,rfl⟩ := ht
  refine ⟨s,rfl,?_⟩
  change s^2 ≤ 1 - (fourier 1 (s : UnitAddCircle)).re
  have he : (fourier 1 (s : UnitAddCircle)).re = Real.cos (2*(Real.pi*s)) := by
    rw [fourier_coe_apply,← Complex.exp_ofReal_mul_I_re]
    congr 2
    push_cast
    ring
  rw [he]
  have h : |s| ≤ 1/2 := by rw [abs_le]; constructor <;> linarith [hs.1,hs.2]
  have hl := Real.mul_le_sin (by positivity : 0 ≤ |Real.pi*s|) (by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos])
  rw [abs_mul,abs_of_pos Real.pi_pos,show 2 / Real.pi * (Real.pi * |s|) = 2 * |s| by
    field_simp; ring] at hl
  have hq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * |s|) hl 2
  rw [mul_pow,sq_abs,← abs_of_pos Real.pi_pos,← abs_mul] at hq
  have he' := Real.sin_sq_eq_half_sub |Real.pi*s|
  rw [show 2 * |Real.pi*s| = |2 * (Real.pi*s)| by rw [abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 2)],Real.cos_abs] at he'
  nlinarith [sq_nonneg s]

theorem second_estimate {f g h : ℝ → ℝ}
    (h₁ : ∀ x, HasDerivAt f (g x) x) (h₂ : ∀ x, HasDerivAt g (h x) x)
    (hb : ∀ x, ‖h x‖ ≤ M) (s : ℝ) :
    ‖f s + f (-s) - 2 * f 0‖ ≤ 2 * M * s^2 := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  have hg (x : ℝ) : ‖g x - g (-x)‖ ≤ M * (2 * |x|) := by
    have h' := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t (_ : t ∈ (univ : Set ℝ)) => (h₂ t).hasDerivWithinAt)
      (fun t _ => hb t) convex_univ (mem_univ (-x)) (mem_univ x)
    simpa [sub_neg_eq_add,← two_mul,Real.norm_eq_abs,abs_mul] using h'
  let F := fun x => f x + f (-x)
  have hd (x : ℝ) : HasDerivAt F (g x - g (-x)) x := by
    have he := (h₁ (-x)).comp x (hasDerivAt_id' x).neg
    simpa [Function.comp_def,F,sub_eq_add_neg] using (h₁ x).add he
  have hb' (x : ℝ) (hx : x ∈ Icc (-|s|) |s|) : ‖g x - g (-x)‖ ≤ M * (2*|s|) :=
    (hg x).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (abs_le.mpr hx) (by norm_num)) hM)
  have hl := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (_ : t ∈ Icc (-|s|) |s|) => (hd t).hasDerivWithinAt) hb' (convex_Icc _ _)
    (by simp : (0:ℝ) ∈ Icc (-|s|) |s|) (abs_le.mp (le_refl |s|))
  simp only [F,neg_zero,sub_zero,← two_mul] at hl
  refine hl.trans_eq ?_
  rw [Real.norm_eq_abs,show M * (2*|s|) * |s| = 2*M*|s|^2 by ring,sq_abs]

/-- Only diagonal second derivatives enter the estimate. -/
theorem axis_bound {G : Signal d} (h : PureC2 G) :
    ∃ A ≥ 0, ∀ (i : Fin d) (x : Cell d) (t : UnitAddCircle),
      ‖G (x + axis i t) + G (x + axis i (-t)) - 2 * G x‖ ≤ 2*A * defect1 t := by
  obtain ⟨G',D,hD⟩ := h
  let A := ∑ i, ‖D i‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => norm_nonneg _
  refine ⟨A,hA,fun i x t => ?_⟩
  obtain ⟨s,rfl,hs⟩ := small_lift t
  have hle : ‖D i‖ ≤ A := Finset.single_le_sum (f := fun j => ‖D j‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hl := second_estimate ((hD i).1 x) ((hD i).2 x)
    (fun r => ((D i).norm_coe_le_norm _).trans hle) s
  simpa using hl.trans (mul_le_mul_of_nonneg_left hs (mul_nonneg two_pos.le hA))

end BlochApprox.ND
