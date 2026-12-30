import BlochApprox.ND.SlopeLaw
import BlochApprox.ND.Bernstein

/-! Sharp lower bounds after arbitrary global reoptimization of bounded,
band-limited sources. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

variable [NeZero d] (B : BasisD d) {G : Signal d} {G' : Fin d → Signal d} {O : Set (Mom d)}

/-- The source is chosen once, before N, p and the competing coefficients.
No uniform spectral gaps or noncrossing hypotheses are imposed. -/
theorem fourier_lower (hc : 0 < c) (hM : 0 < M) (hG : Smooth1 G G') (hn : ¬Flat G)
    (hg : (∫ x, G x) = 1) (hO : MeasurableSet O) (ho : O ⊆ zone B) (hp : 0 < volume O)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V : ND.Cell d → ℝ, Admissible M V ∧ 0 < (∫ x, M - V x) ∧ (∫ x, M - V x) < ε ∧
    ∃ a > 0, ∀ N : ℕ, 0 < N → ∀ p : ℕ, ∀ U, Admissible M U → Cutoff p U →
      a / (Real.sqrt N * ((p:ℝ)+1)^2) ≤ rms B c G O U V N := by
  obtain ⟨V,hv,h₁,h₂,b,hb,h⟩ := slope_lower B hc hM hG hn hg hO ho hp hε
  let C := 1 + 4 * Real.pi * M
  have hC : 0 < C := by unfold C; positivity
  refine ⟨V,hv,h₁,h₂,b/C^2,by positivity,fun N hN p U hU hu => ?_⟩
  obtain ⟨W,hw,hs,he⟩ := cutoff_representative hU hu
  let L := 4 * Real.pi * M * ((p:ℝ)+1)
  have hL : 0 ≤ L := by unfold L; positivity
  have hle : 1+L ≤ C*((p:ℝ)+1) := by unfold L C; linarith [(Nat.cast_nonneg (α := ℝ) p)]
  have hl := h W hw L hL hs N hN
  have e : rms B c G O W V N = rms B c G O U V N := by
    simp only [rms,errorSq,spectralError,he]
  rw [e] at hl
  refine le_trans ?_ hl
  rw [div_div,show C^2 * (Real.sqrt N * ((p:ℝ)+1)^2) =
    Real.sqrt N * (C*((p:ℝ)+1))^2 by ring]
  exact div_le_div_of_nonneg_left hb.le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle 2) (Real.sqrt_nonneg _))

end BlochApprox.ND
