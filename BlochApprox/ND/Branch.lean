import BlochApprox.ND.Implicit

/-! Simultaneous local solution of the normalized reduced eigenvector equation. -/

open Set Filter
open scoped Topology

noncomputable section
namespace BlochApprox.ND

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem product_flat {a : E → W →L[ℝ] W} {b : E → W}
    (ha : DifferentiableAt ℝ a 0) (hb : DifferentiableAt ℝ b 0) (ha₀ : a 0 = 0) (hb₀ : b 0 = 0) :
    HasFDerivAt (fun p => a p (b p)) (0 : E →L[ℝ] W) 0 := by
  simpa [ha₀,hb₀] using ha.hasFDerivAt.clm_apply hb.hasFDerivAt

theorem branch [CompleteSpace E] [CompleteSpace W]
    (A : E →L[ℝ] W →L[ℝ] W) (R : W →L[ℝ] W) (S : W →L[ℝ] W →L[ℝ] W) (u : W) :
    ∃ w : E → W, ContDiffAt ℝ 2 w 0 ∧ w 0 = 0 ∧ HasFDerivAt w (R.comp (A.flip u)) 0 ∧
      ∀ᶠ v in 𝓝 0, w v = R (A v (u+w v) - S (A v (u+w v)) (w v)) := by
  let B : E × W → W →L[ℝ] W := fun p => S (A p.1 (u+p.2))
  let N : E × W → W := fun p => R (A p.1 p.2 - B p p.2)
  have hA : ContDiffAt ℝ 2 (fun p : E × W => A p.1) 0 :=
    A.contDiff.contDiffAt.comp 0 contDiffAt_fst
  have hB : ContDiffAt ℝ 2 B 0 := S.contDiff.contDiffAt.comp 0
    (hA.clm_apply (contDiffAt_const.add contDiffAt_snd))
  have hN : ContDiffAt ℝ 2 N 0 := R.contDiff.contDiffAt.comp 0
    ((hA.clm_apply contDiffAt_snd).sub (hB.clm_apply contDiffAt_snd))
  have hd : HasFDerivAt N (0 : E × W →L[ℝ] W) 0 := by
    have hf := product_flat (hA.differentiableAt (by norm_num)) differentiableAt_snd (by simp) rfl
    have hg := product_flat (hB.differentiableAt (by norm_num)) differentiableAt_snd (by simp [B]) rfl
    simpa [Function.comp_def,N] using R.hasFDerivAt.comp 0 (hf.sub hg)
  obtain ⟨w,hs,hz,ht,he⟩ := implicit_solution (R.comp (A.flip u)) N hN (by simp [N,B]) hd
  refine ⟨w,hs,hz,ht,?_⟩
  filter_upwards [he] with v hv
  simpa [B,N,map_add,map_sub,add_sub_assoc] using hv

end BlochApprox.ND
