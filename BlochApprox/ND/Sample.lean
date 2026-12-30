import BlochApprox.ND.Obstruction
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! A nonconstant kernel has a nonconstant response to a bounded nonnegative
source. This also works for kernels changing sign. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

noncomputable section
namespace BlochApprox.ND

variable {d : ℕ} {H M : ℝ}

def Flat (v : Signal d) := ∃ a, v = ContinuousMap.const (Cell d) a

theorem nonconstant_sample {G : Signal d} (hG : ¬Flat G) (hH : 0 < H) :
    ∃ f, Box H f ∧ ¬Flat (field G f) := by
  obtain ⟨x,y,hxy⟩ : ∃ x y, G y < G x := by
    by_contra! h
    exact hG ⟨G 0,ContinuousMap.ext fun x => le_antisymm (h x 0) (h 0 x)⟩
  let w := test G x - test G y
  let f := fun z => H / (‖w‖+1) * max (w z) 0
  have h0 : 0 < H / (‖w‖+1) := by positivity
  have hc : Continuous f := continuous_const.mul (w.continuous.max continuous_const)
  have hf : Box H f := by
    refine ⟨hc.measurable,fun z => ⟨mul_nonneg h0.le (le_max_right _ _),?_⟩⟩
    calc
      f z ≤ H / (‖w‖+1) * (‖w‖+1) := by
        apply mul_le_mul_of_nonneg_left _ h0.le
        exact le_trans (max_le ((le_abs_self _).trans (w.norm_coe_le_norm _)) (norm_nonneg _))
          (lt_add_one _).le
      _ = H := div_mul_cancel₀ _ (by positivity)
  have hw : 0 < w 0 := by
    change 0 < G (x-0) - G (y-0)
    simpa using sub_pos.mpr hxy
  have hp : 0 < ∫ z, f z * w z := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := 0) (hc.mul w.continuous)
      (int_mul_signal hf.integrable w)
    · intro z
      change 0 ≤ f z * w z
      rcases le_total (w z) 0 with h|h
      · simp [f,max_eq_right h]
      · exact mul_nonneg (hf.2 z).1 h
    · exact (mul_pos (mul_pos h0 (lt_of_lt_of_le hw (le_max_left _ _))) hw).ne'
  refine ⟨f,hf,?_⟩
  rintro ⟨a,ha⟩
  have he : (∫ z, f z * w z) = field G f x - field G f y := by
    simp only [w,ContinuousMap.sub_apply,mul_sub]
    rw [integral_sub (int_mul_signal hf.integrable _) (int_mul_signal hf.integrable _)]
    rw [field_apply hf.integrable,field_apply hf.integrable]
    rfl
  rw [he,ha,ContinuousMap.const_apply,ContinuousMap.const_apply,sub_self] at hp
  exact lt_irrefl _ hp

instance neg_invariant : Measure.IsNegInvariant (volume : Measure (Cell d)) :=
  Measure.IsAddHaarMeasure.isNegInvariant_of_regular _

theorem field_constant (G : Signal d) (a : ℝ) :
    field G (fun _ => a) = ContinuousMap.const (Cell d) (a * ∫ x, G x) := by
  ext x
  rw [field_apply (integrable_const _),integral_const_mul,integral_sub_left_eq_self]
  rfl

theorem field_sub {U V : Cell d → ℝ} (G : Signal d) (hU : Integrable U) (hV : Integrable V) :
    field G (fun x => U x - V x) = field G U - field G V := by
  rw [field,charge_sub hU hV,smooth_sub]
  rfl

end BlochApprox.ND
