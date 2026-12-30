import BlochApprox.ND.SecondOrder

/-! Differentiating a scalar observation of the form L v + B(v,w(v)). -/

open Set Filter
open scoped Topology

noncomputable section
namespace BlochApprox.ND

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem variation {J : E → ℝ} (L : E →L[ℝ] ℝ) (P : E →L[ℝ] W →L[ℝ] ℝ)
    {w : E → W} {T : E →L[ℝ] W} (hs : ContDiffAt ℝ 2 w 0) (hz : w 0 = 0)
    (ht : HasFDerivAt w T 0) (he : ∀ᶠ x in 𝓝 0, J x = L x + P x (w x)) :
    ContDiffAt ℝ 2 J 0 ∧ J 0 = 0 ∧ fderiv ℝ J 0 = L ∧
    ∀ v, bend J 0 v = 2 * P v (T v) := by
  have eq : J =ᶠ[𝓝 0] fun x => L x + P x (w x) := he
  have hj : ContDiffAt ℝ 2 J 0 :=
    (L.contDiff.contDiffAt.add (P.contDiff.contDiffAt.clm_apply hs)).congr_of_eventuallyEq eq
  have hd : HasFDerivAt J L 0 := by
    apply HasFDerivAt.congr_of_eventuallyEq _ eq
    simpa [hz] using L.hasFDerivAt.add (P.hasFDerivAt.clm_apply ht)
  refine ⟨hj,by simp [eq.eq_of_nhds],hd.fderiv,fun v => ?_⟩
  have hh : ∀ᶠ x in 𝓝 0,
      fderiv ℝ J x v = L v + P v (w x) + P x (fderiv ℝ w x v) := by
    filter_upwards [eq.fderiv (𝕜 := ℝ),hs.eventually (by norm_num)] with x hx hx'
    have h := L.hasFDerivAt.add (P.hasFDerivAt.clm_apply
      (hx'.differentiableAt (by norm_num)).hasFDerivAt)
    rw [hx,h.fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
    ring
  have hw : DifferentiableAt ℝ (fun x => fderiv ℝ w x v) 0 :=
    ((hs.fderiv_right (m := 1) le_rfl).differentiableAt le_rfl).clm_apply
      (differentiableAt_const _)
  have hp := ((P v).hasFDerivAt.comp 0 ht).const_add (L v)
  have hq := hp.add (P.hasFDerivAt.clm_apply hw.hasFDerivAt)
  have hd' := (hj.fderiv_right (m := 1) le_rfl).differentiableAt le_rfl
  have hr := hd'.hasFDerivAt.clm_apply (hasFDerivAt_const v (0:E))
  have h := hr.unique (hq.congr_of_eventuallyEq (show (fun x => fderiv ℝ J x v) =ᶠ[𝓝 0]
    fun x => L v + P v (w x) + P x (fderiv ℝ w x v) from hh))
  have ha := DFunLike.congr_fun h v
  simpa [ht.fderiv,bend,two_mul] using ha

end BlochApprox.ND
