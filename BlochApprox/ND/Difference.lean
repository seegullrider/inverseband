import BlochApprox.ND.Curvature

/-! Subtraction rules for second variations. -/

open Set Filter
open scoped Topology

noncomputable section
namespace BlochApprox.ND

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smooth_sub_bend {f g : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0)
    (v : E) : bend (fun x => f x - g x) 0 v = bend f 0 v - bend g 0 v := by
  have h : fderiv ℝ (fun x => f x - g x) =ᶠ[𝓝 0] fun x => fderiv ℝ f x - fderiv ℝ g x := by
    filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with x hx hy
    exact ((hx.differentiableAt (by norm_num)).hasFDerivAt.sub
      (hy.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have h₁ := (hf.fderiv_right (m := 1) le_rfl).differentiableAt le_rfl
  have h₂ := (hg.fderiv_right (m := 1) le_rfl).differentiableAt le_rfl
  unfold bend
  rw [h.fderiv_eq,(h₁.hasFDerivAt.sub h₂.hasFDerivAt).fderiv]
  rfl

def difference (f g h : E → ℝ) (v : E) := (f v - h v) - (h v - g v)

theorem difference_smooth {f g h : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0)
    (hh : ContDiffAt ℝ 2 h 0) (ef : fderiv ℝ f 0 = fderiv ℝ h 0)
    (eg : fderiv ℝ g 0 = fderiv ℝ h 0) :
    ContDiffAt ℝ 2 (difference f g h) 0 ∧ fderiv ℝ (difference f g h) 0 = 0 ∧
    ∀ v, bend (difference f g h) 0 v = bend f 0 v + bend g 0 v - 2 * bend h 0 v := by
  have df := (hf.differentiableAt (by norm_num)).hasFDerivAt
  have dg := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have dh := (hh.differentiableAt (by norm_num)).hasFDerivAt
  refine ⟨(hf.sub hh).sub (hh.sub hg),?_,fun v => ?_⟩
  · simpa only [difference,ef,eg,sub_self] using ((df.sub dh).sub (dh.sub dg)).fderiv
  unfold difference
  rw [smooth_sub_bend (hf.sub hh) (hh.sub hg),smooth_sub_bend hf hh,smooth_sub_bend hh hg]
  ring

end BlochApprox.ND
