import BlochApprox.ND.Sharp
import BlochApprox.ND.SlopeUpper

/-! A shared witness for the Lipschitz and Fourier budgets. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

open Asymptotics

def slopeBest (B : BasisD d) (c : ℝ) (G : Signal d) (M : ℝ)
    (O : Set (Mom d)) (N : ℕ) (V : ND.Cell d → ℝ) (R : ℝ) :=
  fit B c G M O N (fun U => Slope U R) V

def slopeWorst (B : BasisD d) (c : ℝ) (G : Signal d) (M : ℝ)
    (O : Set (Mom d)) (N : ℕ) (R : ℝ) :=
  radius B c G M O N (fun U => Slope U R)

/-- A Lipschitz budget of 4π M (p+1) contains representatives of the
entire Fourier class as far as every band profile is concerned. -/
theorem slope_le_best {B : BasisD d} {G : Signal d} {O : Set (Mom d)}
    {N p : ℕ} {V : ND.Cell d → ℝ} (h : 0 ≤ M) :
    slopeBest B c G M O N V (4*Real.pi*M*((p:ℝ)+1)) ≤ best B c G M O N V p := by
  have h₀ : Admissible M (fun _ : ND.Cell d => 0) :=
    ⟨measurable_const,by intro x; simpa using h⟩
  have hc₀ : Cutoff p (fun _ : ND.Cell d => 0) := by intro j _; simp [coeff]
  apply le_fit B ⟨_,h₀,hc₀⟩
  intro U hU hu
  obtain ⟨W,hW,hw,he⟩ := cutoff_representative hU hu
  have e : rms B c G O W V N = rms B c G O U V N := by
    simp only [rms,errorSq,spectralError,he]
  exact (fit_le B hW (S := fun W => Slope W (4*Real.pi*M*((p:ℝ)+1))) hw).trans_eq e

section Uniform

variable [NeZero d] (B : BasisD d) {G : Signal d} {O : Set (Mom d)}
    (hc : 0 < c) (hM : 0 < M) (hG : PureC2 G) (hn : ¬Flat G) (hg : (∫ x, G x) = 1)
    (hO : MeasurableSet O) (ho : O ⊆ zone B) (hp : 0 < volume O)

include hc hM hG hn hg hO ho hp

/-- Both approximation laws hold for the same target. -/
theorem joint_sandwich {ε : ℝ} (hε : 0 < ε) :
    ∃ V : ND.Cell d → ℝ, Admissible M V ∧ 0 < (∫ x, M - V x) ∧ (∫ x, M - V x) < ε ∧
    ∃ a > 0, ∃ b > 0, ∃ C > 0, ∃ D > 0, ∀ N : ℕ, 0 < N →
      (∀ R : ℝ, 0 ≤ R →
        b / (Real.sqrt N * (1+R)^2) ≤ slopeBest B c G M O N V R ∧
        slopeBest B c G M O N V R ≤ slopeWorst B c G M O N R ∧
        slopeWorst B c G M O N R ≤ slopeWorst B c G M (zone B) N R ∧
        slopeWorst B c G M (zone B) N R ≤ D / (1+R)^2) ∧
      (∀ p : ℕ,
        a / (Real.sqrt N * ((p:ℝ)+1)^2) ≤ best B c G M O N V p ∧
        best B c G M O N V p ≤ worst B c G M O N p ∧
        worst B c G M O N p ≤ worst B c G M (zone B) N p ∧
        worst B c G M (zone B) N p ≤ C / ((p:ℝ)+2)^2) := by
  obtain ⟨_,h₁⟩ := hG.first
  obtain ⟨V,hV,hm,hm',b,hb,hl⟩ := slope_lower B hc hM h₁ hn hg hO ho hp hε
  obtain ⟨C,hC,hu⟩ := fourier_upper B hc hM hG
  obtain ⟨D,hD,hs⟩ := slope_upper B hc hM hG
  let K := 1 + 4 * Real.pi * M
  have hK : 0 < K := by unfold K; positivity
  refine ⟨V,hV,hm,hm',b/K^2,by positivity,b,hb,C,hC,D,hD,fun N hN => ?_⟩
  have hr (R : ℝ) (hR : 0 ≤ R) :=
    optimize B hc ho hV (S := fun U => Slope U R) (u := D/(1+R)^2)
      (fun U hU h => hl U hU R hR h N hN) (fun W hW => by
        obtain ⟨U,hU,ht,he⟩ := hs R hR W hW
        exact ⟨U,hU,ht,he _ (Subset.refl _) N hN⟩)
  refine ⟨hr,fun p => ?_⟩
  let L := 4 * Real.pi * M * ((p:ℝ)+1)
  have hL : 0 ≤ L := by unfold L; positivity
  have hle : 1+L ≤ K*((p:ℝ)+1) := by unfold L K; linarith [Nat.cast_nonneg (α := ℝ) p]
  have lo := (hr L hL).1.trans (slope_le_best (p := p) hM.le)
  refine ⟨le_trans ?_ lo,(optimize B hc ho hV (S := Cutoff p)
    (u := C / ((p:ℝ)+2)^2) (l := 0) (fun _ _ _ => Real.sqrt_nonneg _)
    (fun W hW => ?_)).2⟩
  · rw [div_div,show K^2 * (Real.sqrt N * ((p:ℝ)+1)^2) =
      Real.sqrt N * (K*((p:ℝ)+1))^2 by ring]
    exact div_le_div_of_nonneg_left hb.le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle 2) (Real.sqrt_nonneg _))
  · obtain ⟨U,hU,ht,he⟩ := hu p W hW
    exact ⟨U,hU,ht,he _ (Subset.refl _) N hN⟩

end Uniform

variable [NeZero d] (B : BasisD d) {G : Signal d} {G' : Fin d → Signal d} {O : Set (Mom d)}
    (hc : 0 < c) (hM : 0 < M) (hG : Smooth1 G G') (hn : ¬Flat G) (hg : (∫ x, G x) = 1)
    (hO : MeasurableSet O) (ho : O ⊆ zone B) (hp : 0 < volume O)

include hc hM hG hn hg hO ho hp

/-- Exact quadratic decay in the real slope budget. -/
theorem sharp_slope {N : ℕ} (hN : 0 < N) :
    IsTheta atTop (slopeWorst B c G M O N) (fun R : ℝ => 1 / R^2) ∧
      Tendsto (slopeWorst B c G M O N) atTop (𝓝 0) := by
  obtain ⟨V,hV,_,_,b,hb,hl⟩ := slope_lower B hc hM hG hn hg hO ho hp zero_lt_one
  obtain ⟨D,hD,hs⟩ := first_order_slope_upper B hc hM hG hN
  apply quadratic_rate tendsto_id (show 0 < b / Real.sqrt N by positivity) hD
  intro R hR
  obtain ⟨h₁,h₂,h₃,h₄⟩ :=
    optimize B hc ho hV (S := fun U => Slope U R) (u := D/(1+R)^2)
      (fun U hU h => hl U hU R hR h N hN) (fun W hW => by
        obtain ⟨U,hU,ht,he⟩ := hs R hR W hW
        exact ⟨U,hU,ht,he _ (Subset.refl _)⟩)
  rw [div_div]
  exact ⟨h₁.trans h₂,h₃.trans h₄⟩

end BlochApprox.ND
