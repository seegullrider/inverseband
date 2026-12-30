import BlochApprox.ND.FourierLower
import BlochApprox.ND.Upper
import BlochApprox.ND.Optimization
import BlochApprox.ND.Rate
import BlochApprox.ND.FormComparison

/-! Sharp Fourier approximation on any positive-volume observation window. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

open Asymptotics

section Uniform

variable [NeZero d] (B : BasisD d) {G : Signal d} {O : Set (Mom d)}
    (hc : 0 < c) (hM : 0 < M) (hG : PureC2 G) (hn : ¬Flat G) (hg : (∫ x, G x) = 1)
    (hO : MeasurableSet O) (ho : O ⊆ zone B) (hp : 0 < volume O)

include hc hM hG hn hg hO ho hp

/-- The same attainable target V works for all positive band counts and
all cutoffs, even with unrestricted refitting inside the source box. -/
theorem sharp_sandwich {ε : ℝ} (hε : 0 < ε) :
    ∃ V : ND.Cell d → ℝ, Admissible M V ∧ 0 < (∫ x, M - V x) ∧ (∫ x, M - V x) < ε ∧
    ∃ a > 0, ∃ C > 0, ∀ N : ℕ, 0 < N → ∀ p : ℕ,
      a / (Real.sqrt N * ((p:ℝ)+1)^2) ≤ best B c G M O N V p ∧
      best B c G M O N V p ≤ worst B c G M O N p ∧
      worst B c G M O N p ≤ worst B c G M (zone B) N p ∧
      worst B c G M (zone B) N p ≤ C / ((p:ℝ)+2)^2 := by
  obtain ⟨_,h₁⟩ := hG.first
  obtain ⟨V,hV,hm,hm',a,ha,hl⟩ := fourier_lower B hc hM h₁ hn hg hO ho hp hε
  obtain ⟨C,hC,hu⟩ := fourier_upper B hc hM hG
  refine ⟨V,hV,hm,hm',a,ha,C,hC,fun N hN p =>
    optimize B hc ho hV (hl N hN p) (fun W hW => ?_)⟩
  obtain ⟨U,hU,hs,he⟩ := hu p W hW
  exact ⟨U,hU,hs,he _ (Subset.refl _) N hN⟩

end Uniform

variable [NeZero d] (B : BasisD d) {G : Signal d} {G' : Fin d → Signal d} {O : Set (Mom d)}
    (hc : 0 < c) (hM : 0 < M) (hG : Smooth1 G G') (hn : ¬Flat G) (hg : (∫ x, G x) = 1)
    (hO : MeasurableSet O) (ho : O ⊆ zone B) (hp : 0 < volume O)

include hc hM hG hn hg hO ho hp

/-- For C¹ kernels the upper constant may depend on the band count.
The target and the lower constant are still independent of N. -/
theorem sharp_sandwich_c1 {ε : ℝ} (hε : 0 < ε) :
    ∃ V : ND.Cell d → ℝ, Admissible M V ∧ 0 < (∫ x, M - V x) ∧ (∫ x, M - V x) < ε ∧
    ∃ a > 0, ∀ N : ℕ, 0 < N → ∃ C > 0, ∀ p : ℕ,
      a / (Real.sqrt N * ((p:ℝ)+1)^2) ≤ best B c G M O N V p ∧
      best B c G M O N V p ≤ worst B c G M O N p ∧
      worst B c G M O N p ≤ worst B c G M (zone B) N p ∧
      worst B c G M (zone B) N p ≤ C / ((p:ℝ)+2)^2 := by
  obtain ⟨V,hV,hm,hm',a,ha,hl⟩ := fourier_lower B hc hM hG hn hg hO ho hp hε
  refine ⟨V,hV,hm,hm',a,ha,fun N hN => ?_⟩
  obtain ⟨C,hC,hu⟩ := first_order_upper B hc hM hG hN
  refine ⟨C,hC,fun p =>
    optimize B hc ho hV (hl N hN p) (fun W hW => ?_)⟩
  obtain ⟨U,hU,hs,he⟩ := hu p W hW
  exact ⟨U,hU,hs,he _ (Subset.refl _)⟩

/-- Both the fixed witness and the worst-case best fit converge to zero with
the exact exponent two. The band count is fixed in each asymptotic. -/
theorem sharp_rate {ε : ℝ} (hε : 0 < ε) :
    ∃ V : ND.Cell d → ℝ, Admissible M V ∧ 0 < (∫ x, M - V x) ∧ (∫ x, M - V x) < ε ∧
      ∀ N : ℕ, 0 < N →
        (IsTheta atTop (best B c G M O N V) (fun p : ℕ => 1 / (p:ℝ)^2) ∧
         Tendsto (best B c G M O N V) atTop (𝓝 0)) ∧
        (IsTheta atTop (worst B c G M O N) (fun p : ℕ => 1 / (p:ℝ)^2) ∧
         Tendsto (worst B c G M O N) atTop (𝓝 0)) := by
  obtain ⟨V,hV,hm,hm',a,ha,h'⟩ := sharp_sandwich_c1 B hc hM hG hn hg hO ho hp hε
  refine ⟨V,hV,hm,hm',fun N hN => ?_⟩
  obtain ⟨C,hC,h⟩ := h' N hN
  have hp' : 0 < a / Real.sqrt N := by positivity
  constructor
  · apply quadratic_rate tendsto_natCast_atTop_atTop hp' hC
    intro p _
    obtain ⟨hl,hw,hz,hu⟩ := h p
    rw [div_div,add_comm (1:ℝ)]
    exact ⟨hl,(hw.trans (hz.trans hu)).trans
      (div_le_div_of_nonneg_left hC.le (by positivity) (by nlinarith))⟩
  · apply quadratic_rate tendsto_natCast_atTop_atTop hp' hC
    intro p _
    obtain ⟨hl,hw,hz,hu⟩ := h p
    rw [div_div,add_comm (1:ℝ)]
    exact ⟨hl.trans hw,(hz.trans hu).trans
      (div_le_div_of_nonneg_left hC.le (by positivity) (by nlinarith))⟩

end BlochApprox.ND
