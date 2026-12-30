import BlochApprox.ND.Branch
import BlochApprox.ND.CompactFamilies
import BlochApprox.ND.Average
import BlochApprox.ND.Variation
import BlochApprox.ND.QuadraticKernel

/-! Fréchet derivatives of a patch average via a single Banach-space
implicit equation for the entire compact family of reduced wave functions. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ]

def familyS : Family K d →L[ℝ] Family K d →L[ℝ] Family K d :=
  (liftB (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Modes d →L[ℝ] Modes d)).comp (liftL origin)

omit [MeasurableSpace K] [BorelSpace K] in
theorem familyS_apply (u w : Family K d) (x : K) :
    familyS u w x = origin (u x) • w x := rfl

def response : Signal d →L[ℝ] Family K d →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ (Family K d) (Family K d) ℝ)
    ((avg μ).comp (liftL origin))).comp familyOp

theorem response_apply (v : Signal d) (u : Family K d) :
    response μ v u = ∫ x, origin (op v (u x)) ∂μ := rfl

variable (B : BasisD d) (k : C(K,Mom d)) {δ : ℝ} (hδ : 0 < δ)

def firstWave (c : ℝ) (hδ : 0 < δ) :=
  (familyR B c hδ k).comp (familyOp.flip (ContinuousMap.const K (e d)))

omit [MeasurableSpace K] [BorelSpace K] in
theorem firstWave_apply (v : Signal d) (x : K) :
    firstWave B k c hδ v x = reduced B c hδ (k x) (op v (e d)) := rfl

omit [MeasurableSpace K] [BorelSpace K] in
theorem loss_branch [NeZero d] (hc : 0 < c) (hk : ∀ x, k x ∈ zone B)
    (hS : ∀ x, Separated B c (k x) δ) :
    ∃ w : Signal d → Family K d, ContDiffAt ℝ 2 w 0 ∧ w 0 = 0 ∧
      HasFDerivAt w (firstWave B k c hδ) 0 ∧
      ∀ᶠ v in 𝓝 0, ∀ x, loss B c (k x) v = meanL v + origin (op v (w v x)) := by
  let E := ContinuousMap.const K (e d)
  obtain ⟨w,hs,hz,ht,he⟩ := branch familyOp (familyR B c hδ k) familyS E
  refine ⟨w,hs,hz,ht,?_⟩
  have hv : ∀ᶠ v : Signal d in 𝓝 0, 3*‖v‖ < δ :=
    (continuous_const.mul continuous_norm).continuousAt.eventually
      (gt_mem_nhds (by simpa using hδ))
  have hw := hs.continuousAt.norm.eventually (gt_mem_nhds (show ‖w 0‖ < 1 by simp [hz]))
  filter_upwards [he,hv,hw] with v he' hv' hw' x
  have hrow : w v x = reduced B c hδ (k x)
      (op v (e d + w v x) - energy v (w v x) • w v x) :=
    DFunLike.congr_fun he' x
  rw [identify_loss B hδ (k x) hc (hk x) (hS x) v hv' (w v x)
    (((w v).norm_coe_le_norm x).trans hw'.le) hrow,energy,map_add,map_add]
  have hm : origin (op v (e d)) = meanL v := by
    change (op v (e d) 0).re = _
    rw [op_e_zero,Complex.ofReal_re,meanL_apply]
  rw [hm]

set_option maxHeartbeats 600000 in
theorem observe_smooth [NeZero d] (hc : 0 < c) (hk : ∀ x, k x ∈ zone B)
    (hS : ∀ x, Separated B c (k x) δ) :
    ContDiffAt ℝ 2 (observe μ B c k) 0 ∧ observe μ B c k 0 = 0 ∧
    fderiv ℝ (observe μ B c k) 0 = meanL ∧
    ∀ v, bend (observe μ B c k) 0 v = 2 * ∫ x, quadratic B c hδ (k x) v ∂μ := by
  obtain ⟨w,hs,hz,ht,he⟩ := loss_branch B k hδ hc hk hS
  have eq : ∀ᶠ v in 𝓝 0, observe μ B c k v = meanL v + response μ v (w v) := by
    filter_upwards [he] with v hv
    have hi : Integrable (fun x => origin (op v (w v x))) μ :=
      (origin.continuous.comp ((op v).continuous.comp (w v).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [observe,response_apply]
    simp_rw [hv]
    rw [integral_add (integrable_const _) hi]
    simp
  obtain ⟨ha,hb,hd,hq⟩ := variation meanL (response μ) hs hz ht eq
  refine ⟨ha,hb,hd,fun v => ?_⟩
  simp only [hq,response_apply,firstWave_apply,quadratic]

end BlochApprox.ND
