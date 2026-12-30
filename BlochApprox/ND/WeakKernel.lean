import BlochApprox.ND.Lone

/-! Weak partials on the torus, defined by integration by parts.
Testing against an integrated translate gives the fundamental theorem in L¹. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators

noncomputable section
namespace BlochApprox.ND
variable {d : ℕ} {H : ℝ}
local instance : Fact (1 ≤ (1:ℝ≥0∞)) := ⟨le_rfl⟩

def W11 (G : Kernel d) (D : Fin d → Kernel d) : Prop :=
  ∀ i, ∀ φ ψ : Signal d, Partial φ i ψ →
    (∫ x, G x * ψ x) = -(∫ x, D i x * φ x)

def back (i : Fin d) (φ : Signal d) (s : ℝ) := shift (-(axis i s)) φ

theorem axis_real (i : Fin d) : Continuous (fun t : ℝ => axis i t) :=
  (axis_continuous i).comp (by fun_prop)

theorem back_cont (i : Fin d) (φ : Signal d) : Continuous (back i φ) :=
  (continuous_shift φ).comp (axis_real i).neg

theorem primitive_partial (i : Fin d) (φ : Signal d) (s : ℝ) :
    Partial (∫ r in (0:ℝ)..s, back i φ r) i (φ - back i φ s) := by
  intro x t
  let F (r : ℝ) := φ (x + axis i r)
  have hc : Continuous F := φ.continuous.comp (continuous_const.add (axis_real i))
  have hd (u : ℝ) := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 u) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he (u : ℝ) :
      (∫ r in (0:ℝ)..s, back i φ r) (x + axis i u) =
      (∫ r in (0:ℝ)..u, F r) - ∫ r in (0:ℝ)..u-s, F r := by
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 u)
      (hc.intervalIntegrable 0 (u-s))]
    have e := (ContinuousMap.evalCLM ℝ (x+axis i u)).intervalIntegral_comp_comm (μ := volume)
      ((back_cont i φ).intervalIntegrable 0 s)
    have hs := intervalIntegral.integral_comp_sub_left (a := 0) (b := s) F u
    rw [sub_zero] at hs
    rw [← hs]
    rw [← show _ = (∫ r in (0:ℝ)..s, back i φ r) (x + axis i u) from e]
    apply intervalIntegral.integral_congr
    intro r _
    change φ (x + axis i u + -axis i r) = φ (x + axis i (↑(u-r) : UnitAddCircle))
    simp [sub_eq_add_neg,axis_add,axis,Pi.single_neg,Pi.single_add,add_assoc]
  simp_rw [he]
  have h := (hd t).sub ((hd (t-s)).comp t ((hasDerivAt_id' t).sub_const s))
  simpa [F,back,Function.comp_def,sub_eq_add_neg,axis,Pi.single_neg,Pi.single_add,add_assoc] using h


theorem W11.fundamental {G : Kernel d} {D : Fin d → Kernel d} (h : W11 G D)
    (i : Fin d) (s : ℝ) :
    turn (axis i s) G - G = ∫ r in (0:ℝ)..s, turn (axis i r) (D i) := by
  apply sub_eq_zero.mp
  apply pairing_separates
  intro φ
  have hc := (continuous_turn (D i)).comp (axis_real i)
  have hφ := h i _ _ (primitive_partial i φ s)
  rw [← charge_apply (L1.integrable_coeFn G),← charge_apply (L1.integrable_coeFn (D i)),map_sub] at hφ
  rw [map_sub,map_sub,pairing_turn,pairing_eq,
    ← (pairing φ).intervalIntegral_comp_comm (show IntervalIntegrable
      (fun r : ℝ => turn (axis i r) (D i)) volume 0 s from hc.intervalIntegrable _ _)]
  simp_rw [pairing_turn]
  have he := (WeakDual.toNormedDual (charge (D i))).intervalIntegral_comp_comm
    ((back_cont i φ).intervalIntegrable (μ := volume) 0 s)
  change (∫ r in (0:ℝ)..s, charge (D i) (back i φ r)) = charge (D i) _ at he
  unfold back at *
  rw [he]
  linarith

theorem W11.deriv {G : Kernel d} {D : Fin d → Kernel d} (h : W11 G D)
    (i : Fin d) : HasDerivAt (fun s : ℝ => turn (axis i s) G) (D i) 0 := by
  have hc : Continuous (fun s : ℝ => turn (axis i s) (D i)) :=
    (continuous_turn (D i)).comp (axis_real i)
  have e := (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 0) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const G
  simp only [AddCircle.coe_zero,axis_zero,turn_zero] at e
  exact e.congr_of_eventuallyEq (Eventually.of_forall fun t => (sub_eq_iff_eq_add.mp (h.fundamental i t)))

end BlochApprox.ND
