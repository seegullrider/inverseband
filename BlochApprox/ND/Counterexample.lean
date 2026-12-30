import BlochApprox.ND.SmoothArcs

/-! Failure of quadratic growth at arbitrarily small distances, even with
smooth competitors. Both distances take the infimum over all optimizers. -/
open MeasureTheory Set Filter Real UnitAddTorus
open scoped Topology ENNReal ComplexConjugate

noncomputable section
namespace BlochApprox.ND.Quartic

local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

variable {α : ℝ}

theorem smooth_failure (ha : α ≠ 0) {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ∃ f : X → ℝ, Box 1 f ∧ ContDiff ℝ ⊤ (fun t : ℝ => f (pt t)) ∧
      separation f half < r ∧
      dist (field (kernel α) f) (field (kernel α) half) < r ∧
      0 < loss α f ∧ loss α f < c * sourceDist α f ^ 2 ∧
      loss α f < c * fieldDist α f ^ 2 := by
  let K := ‖kernel α‖
  have hk : 0 ≤ K := norm_nonneg _
  let δ := min (1/4) (min (c/2) (r/(2*(K+1))))
  have hd : 0 < δ := by unfold δ; positivity
  have hs : δ ≤ 1/4 := min_le_left _ _
  have hd' : δ ≤ c/2 := (min_le_right _ _).trans (min_le_left _ _)
  have he : δ*(2*(K+1)) ≤ r :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hr₁ : δ < r := by nlinarith
  have hr₂ : δ*K < r := by nlinarith
  have hc' : δ^4 < c*δ^2 := by
    rw [show δ^4 = δ^2*δ^2 by ring]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    nlinarith
  let m := 1/2+δ
  have hm : m ∈ Icc (0:ℝ) 1 := ⟨by unfold m; positivity, by unfold m; linarith⟩
  obtain ⟨_,hl,hδ,_⟩ := quartic_family ha hd (by linarith)
  have hd₁ : Tendsto (fun n => separation (soft m n) half) atTop (𝓝 δ) := by
    rw [← hδ]
    exact soft_dist m _ (arc_box _)
  have hd₂ : Tendsto (fun n => separation (soft m n) half * K) atTop (𝓝 (δ*K)) :=
    hd₁.mul_const _
  have hv : Tendsto (fun n => loss α (soft m n)) atTop (𝓝 (δ^4)) := by
    rw [← hl]
    exact ((score_smooth α).continuous.continuousAt.tendsto.comp (soft_field α m)).neg
  have hb : Tendsto (fun n => c * |(∫ x, soft m n x) - 1/2| ^ 2) atTop (𝓝 (c*δ^2)) := by
    have h := (((soft_mass hm).sub_const (1/2)).abs.pow 2).const_mul c
    rwa [show m - 1/2 = δ by unfold m; ring,abs_of_pos hd] at h
  obtain ⟨n,h₁,h₂,h₃,h₄⟩ := ((hd₁.eventually (gt_mem_nhds hr₁)).and
    ((hd₂.eventually (gt_mem_nhds hr₂)).and
    ((hv.eventually (lt_mem_nhds (by positivity : 0 < δ^4))).and
      ((hb.sub hv).eventually (lt_mem_nhds (sub_pos.mpr hc')))))).exists
  have h₄ := sub_pos.mp h₄
  have hf := soft_box m n
  refine ⟨_,hf,soft_smooth m n,h₁,(field_lip α hf (arc_box _)).trans_lt h₂,h₃,
    h₄.trans_le ?_,h₄.trans_le ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (source_bounds ha hf).1 2) hc.le
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (field_lower ha hf) 2) hc.le


/-- A positive normalized smooth kernel and a translation-invariant objective
satisfy the slope law but neither local quadratic growth estimate. -/
theorem counterexample (ha : α ≠ 0) (hs : |α| < 1) :
    (∀ x, 0 < kernel α x) ∧ (∫ x, kernel α x) = 1 ∧
    ContDiff ℝ 2 (score α) ∧ (∀ v x, score α (shift x v) = score α v) ∧
    half ∈ optimal α ∧ (∀ f, Box 1 f → score α (field (kernel α) f) ≤ 0) ∧
    (∃ D, Smooth1 (kernel α) D ∧ ∀ f ∈ optimal α,
      bend (score α) (field (kernel α) f) (field (D 0) f) = 8) ∧
    (∃ a > 0, ∀ f, Box 1 f → ∀ L : ℝ, 0 ≤ L → Slope f L →
      a ≤ loss α f * (1+L)^2) ∧
    (∀ c r : ℝ, 0 < c → 0 < r → ∃ f : X → ℝ, Box 1 f ∧
      ContDiff ℝ ⊤ (fun t : ℝ => f (pt t)) ∧
      separation f half < r ∧ dist (field (kernel α) f) (field (kernel α) half) < r ∧
      0 < loss α f ∧ loss α f < c * sourceDist α f ^ 2 ∧
      loss α f < c * fieldDist α f ^ 2) := by
  have hn : (fun _ : Fin 1 => (1:ℤ)) ≠ 0 := by
    intro h
    have e := congrFun h 0
    norm_num at e
  obtain ⟨D,hD⟩ := (cosine_smooth (d := 1) (fun _ => 1) α).first
  refine ⟨cosine_positive _ hs,cosine_mass hn α,score_smooth α,invariant α,
    half_optimal ha,fun _ hf => score_le ha hf,⟨D,hD,fun _ hf => bend_eight hD ha hf.1 hf.2⟩,
    ?_,fun _ _ hc hr => smooth_failure ha hc hr⟩
  simpa only [zero_sub,loss] using score_gap ha

end BlochApprox.ND.Quartic
