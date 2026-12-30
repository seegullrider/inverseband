import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! A convenient Banach-space implicit equation with vanishing nonlinear part. -/

open Set Filter
open scoped Topology

noncomputable section
namespace BlochApprox.ND

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem implicit_solution [CompleteSpace E] [CompleteSpace W]
    (L : E →L[ℝ] W) (N : E × W → W) (hN : ContDiffAt ℝ 2 N 0)
    (h₀ : N 0 = 0) (h₁ : HasFDerivAt N (0 : E × W →L[ℝ] W) 0) :
    ∃ w : E → W, ContDiffAt ℝ 2 w 0 ∧ w 0 = 0 ∧ HasFDerivAt w L 0 ∧
      ∀ᶠ v in 𝓝 0, w v = L v + N (v,w v) := by
  let F : E × W → E × W := fun p => (p.1,p.2-N p)
  have hs : ContDiffAt ℝ 2 F 0 := contDiffAt_fst.prodMk (contDiffAt_snd.sub hN)
  have hz : F 0 = 0 := by simp [F,h₀]
  let I := ContinuousLinearEquiv.refl ℝ (E × W)
  have hd : HasFDerivAt F (I : (E × W) →L[ℝ] E × W) 0 := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : E × W))).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : E × W))).sub h₁)
    rw [sub_zero] at h
    exact h
  have h₂ : (1 : WithTop ENat) ≤ 2 := by norm_num
  let g := hs.localInverse (f' := I) hd h₂
  have hg : ContDiffAt ℝ 2 g (F 0) := hs.to_localInverse hd h₂
  have hg₀ : g (F 0) = 0 := hs.localInverse_apply_image hd h₂
  have hstrict := hs.hasStrictFDerivAt' hd h₂
  have hg₁ : HasFDerivAt g (I.symm : (E × W) →L[ℝ] E × W) (F 0) :=
    (hstrict.to_localInverse (f' := I)).hasFDerivAt
  have hg' : ∀ᶠ y in 𝓝 (F 0), F (g y) = y := hstrict.eventually_right_inverse (f' := I)
  let P := (ContinuousLinearMap.id ℝ E).prod L
  have hp : P 0 = F 0 := by rw [map_zero,hz]
  rw [← hp] at hg hg₀ hg₁ hg'
  refine ⟨fun v => (g (P v)).2,(hg.comp 0 P.contDiff.contDiffAt).snd,
    congrArg Prod.snd hg₀,(hg₁.comp 0 P.hasFDerivAt).snd,?_⟩
  filter_upwards [(P.continuous.tendsto 0).eventually hg'] with v hv
  have hf : (g (P v)).1 = v := congrArg Prod.fst hv
  have hr : (g (P v)).2 - N (g (P v)) = L v := congrArg Prod.snd hv
  rw [show (v,(g (P v)).2) = g (P v) by exact Prod.ext hf.symm rfl]
  exact sub_eq_iff_eq_add.mp hr

end BlochApprox.ND
