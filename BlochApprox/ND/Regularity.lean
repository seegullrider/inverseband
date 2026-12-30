import BlochApprox.ND.Translation

/-! Coordinate derivatives on the periodic lift. On the compact torus,
continuous partials yield derivatives in the supremum norm. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

noncomputable section
namespace BlochApprox.ND

variable {d : ℕ} {H M : ℝ}

def Partial (v : Signal d) (i : Fin d) (w : Signal d) :=
  ∀ (x : Cell d) (s : ℝ), HasDerivAt (fun t : ℝ => v (x + axis i t)) (w (x + axis i s)) s

def PureC2 (v : Signal d) :=
  ∃ (w z : Fin d → Signal d), ∀ i, Partial v i (w i) ∧ Partial (w i) i (z i)

theorem eval_deriv {G : Signal d} {G' : Fin d → Signal d} (h : Smooth1 G G')
    (x : Cell d) (i : Fin d) (s : ℝ) :
    HasDerivAt (fun t : ℝ => G (x + axis i t)) (G' i (x + axis i s)) s := by
  have hd := shift_deriv h i 0 s
  simp only [zero_add] at hd
  exact (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt s hd

theorem smooth1_iff {G : Signal d} {G' : Fin d → Signal d} :
    Smooth1 G G' ↔ ∀ i, Partial G i (G' i) := by
  constructor
  · exact fun h i x s => eval_deriv h x i s
  intro h i
  rw [hasDerivAt_iff_tendsto_slope_zero,Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hc : Continuous (fun s : ℝ => shift (axis i s) (G' i)) :=
    (continuous_shift (G' i)).comp ((axis_continuous i).comp (by fun_prop))
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) (ε/2) (by positivity)
  refine ⟨δ,hδ,fun s hs hsd => ?_⟩
  have hs' : s ≠ 0 := hs
  rw [zero_add,AddCircle.coe_zero,axis_zero,shift_zero]
  apply (ContinuousMap.dist_lt_iff hε).mpr
  intro x
  let f := fun t : ℝ => G (x + axis i t) - t * G' i x
  let df := fun t : ℝ => G' i (x + axis i t) - G' i x
  have hdf (t : ℝ) : HasDerivAt f (df t) t := by
    simpa only [f,df,one_mul] using (h i x t).sub ((hasDerivAt_id' t).mul_const (G' i x))
  have hb (t : ℝ) (ht : t ∈ Metric.ball (0:ℝ) δ) : ‖df t‖ ≤ ε/2 := by
    have e := (ContinuousMap.dist_lt_iff (by positivity : 0 < ε/2)).mp (hd ht) x
    simpa [df,dist_eq_norm] using e.le
  have hl := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hdf t).hasDerivWithinAt) hb (convex_ball _ _)
    (Metric.mem_ball_self hδ) (show s ∈ Metric.ball (0:ℝ) δ from hsd)
  simp only [f,AddCircle.coe_zero,axis_zero,add_zero,zero_mul,sub_zero] at hl
  rw [Real.dist_eq,ContinuousMap.smul_apply,ContinuousMap.sub_apply,shift_apply,smul_eq_mul]
  have he : s⁻¹ * (G (x + axis i s) - G x) - G' i x =
      s⁻¹ * (G (x + axis i s) - s * G' i x - G x) := by field_simp; ring
  rw [he,abs_mul,abs_inv]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [inv_mul_le_iff₀ (abs_pos.mpr hs'),mul_comm |s|]
  exact hl

theorem Smooth2.pure {G : Signal d} (h : Smooth2 G) : PureC2 G := by
  obtain ⟨w,hw,hw'⟩ := h
  choose z hz using hw'
  exact ⟨w,fun i => z i i,fun i => ⟨smooth1_iff.mp hw i,smooth1_iff.mp (hz i) i⟩⟩

theorem PureC2.first {G : Signal d} (h : PureC2 G) : ∃ G', Smooth1 G G' := by
  obtain ⟨w,_,hw⟩ := h
  exact ⟨w,smooth1_iff.mpr (fun i => (hw i).1)⟩

end BlochApprox.ND
