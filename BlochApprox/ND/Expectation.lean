import BlochApprox.ND.WaveShift
import BlochApprox.ND.Regularity

/-! A second difference of the Rayleigh quotient costs only one derivative
of the field. Translation of the wave supplies the other factor. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

local instance exp_two : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
local instance exp_one : Fact (1 ≤ (1:ℝ≥0∞)) := ⟨le_refl _⟩

theorem mixed_bound (u v : Modes d) (w : Signal d) :
    |(⟪u,op w v⟫_ℂ).re| ≤ ‖u‖ * (‖w‖ * ‖v‖) :=
  (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (op_bound w v) (norm_nonneg _)))

def expect (u : Modes d) : Signal d →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v => (⟪u,op v u⟫_ℂ).re
      map_add' := fun v w => by rw [op_add,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re]
      map_smul' := fun r v => by
        rw [op_smul,ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right]
        simp }
    (‖u‖^2) (fun v => by
      rw [Real.norm_eq_abs]
      exact (mixed_bound u u v).trans_eq (by ring))

theorem expect_apply (u : Modes d) (v : Signal d) :
    expect u v = (⟪u,op v u⟫_ℂ).re := rfl

theorem expect_lip {u w : Modes d} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (v : Signal d) :
    ‖expect u v - expect w v‖ ≤ 2 * ‖u-w‖ * ‖v‖ := by
  have he : expect u v - expect w v =
      (⟪u-w,op v u⟫_ℂ).re + (⟪w,op v (u-w)⟫_ℂ).re := by
    rw [expect_apply,expect_apply,map_sub,inner_sub_left,inner_sub_right,Complex.sub_re,Complex.sub_re]
    ring
  rw [he,Real.norm_eq_abs]
  apply (abs_add_le _ _).trans
  refine (add_le_add (mixed_bound (u-w) u v) (mixed_bound w (u-w) v)).trans_eq ?_
  rw [hu,hw]
  ring

theorem expect_integral (u : Modes d) (v : Signal d) :
    expect u v = ∫ x, v x * ‖fourierD.symm u x‖^2 := by
  rw [expect_apply,pair,potentialDual,boundedSourceWeakDual_apply]
  apply integral_congr_ae
  filter_upwards [waveDensity_ae volume (synthesis u)] with x hx
  rw [hx]
  rfl

theorem expect_shift (u : Modes d) (v : Signal d) (a : ND.Cell d) :
    expect (translateWave a u) (shift a v) = expect u v := by
  rw [expect_integral,expect_integral,
    ← integral_add_right_eq_self (fun x => v x * ‖fourierD.symm u x‖ ^ 2) a]
  apply integral_congr_ae
  filter_upwards [translateWave_ae a u] with x hx
  rw [hx,shift_apply]

def energyShift (u : Modes d) (v : Signal d) : Signal d :=
  ⟨fun x => expect u (shift x v),(expect u).continuous.comp (continuous_shift v)⟩

theorem energyShift_bound (u : Modes d) (hu : ‖u‖ = 1) (v : Signal d) (x a : ND.Cell d) :
    ‖energyShift u v (x+a) + energyShift u v (x+ -a) - 2 * energyShift u v x‖ ≤
      2 * ‖translateWave a u-u‖ * ‖shift a v-v‖ := by
  let w := shift x v
  have he : expect (translateWave a u) w = expect u (shift (-a) w) := by
    simpa [← shift_add] using expect_shift u (shift (-a) w) a
  have h := expect_lip hu ((translateWave_norm a u).trans hu) (shift a w - w)
  have hl : ‖shift a w - w‖ ≤ ‖shift a v - v‖ := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr (fun y => ?_)
    simpa [w,shift_apply,add_right_comm y a x] using (shift a v - v).norm_coe_le_norm (y+x)
  rw [map_sub,map_sub,expect_shift,he,norm_sub_rev u] at h
  simp only [energyShift,ContinuousMap.coe_mk,add_comm x,shift_add]
  change ‖expect u (shift a w) + expect u (shift (-a) w) - 2 * expect u w‖ ≤ _
  rw [show expect u (shift a w) + expect u (shift (-a) w) - 2 * expect u w =
    (expect u (shift a w) - expect u w) - (expect u w - expect u (shift (-a) w)) by ring]
  exact h.trans (mul_le_mul_of_nonneg_left hl (by positivity))

end BlochApprox.ND
