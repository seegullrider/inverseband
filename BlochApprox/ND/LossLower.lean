import BlochApprox.ND.PatchMean
import BlochApprox.ND.Detection

/-! A fixed, arbitrarily small target and a first-band L² obstruction on O. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

variable (B : BasisD d) (c : ℝ) (O : Set (Mom d))

def lossDist (v w : Signal d) := Real.sqrt (∫ k in O, (loss B c k v - loss B c k w)^2)

private theorem triple_abs {a b c x y z r : ℝ} (ha : |a-x| ≤ r)
    (hb : |b-y| ≤ r) (hc : |c-z| ≤ r) :
    |c-z| + |((a-c)-(c-b)) - ((x-z)-(z-y))| ≤ 5*r := by
  refine le_trans (add_le_add hc (show |((a-c)-(c-b)) - ((x-z)-(z-y))| ≤ 4*r from ?_))
    (by linarith)
  rw [abs_le] at *
  constructor <;> linarith

variable {c O} [NeZero d] (hc : 0 < c) (ho : O ⊆ zone B)
include hc ho

theorem observation_bound {P : Set (Mom d)} (hP : IsCompact P) (hp : 0 < volume P)
    (a : Mom d) (h : ∀ t ∈ P, t ∈ O ∧ t+a ∈ O ∧ t+(-a) ∈ O) (v w : Signal d) :
    |observe (patchProb P) B c (patchMap P) v - observe (patchProb P) B c (patchMap P) w| +
    |contrast (patchProb P) B (patchMap P) a c v - contrast (patchProb P) B (patchMap P) a c w| ≤
      (5 * (Real.sqrt (volume.real P))⁻¹) * lossDist B c O v w := by
  letI : CompactSpace P := isCompact_iff_compactSpace.mp hP
  letI : IsProbabilityMeasure (patchProb P) := patch_probability hP hp
  have hb (b : Mom d) (hs : ∀ t ∈ P, t+b ∈ O) :
      |observe (patchProb P) B c (translated (patchMap P) b) v -
       observe (patchProb P) B c (translated (patchMap P) b) w| ≤
        (Real.sqrt (volume.real P))⁻¹ * lossDist B c O v w := by
    let k := translated (patchMap P) b
    have hk : ∀ x, k x ∈ zone B := fun x => ho (hs _ x.2)
    unfold observe
    rw [← integral_sub (loss_integrable (patchProb P) B k hc hk v)
      (loss_integrable (patchProb P) B k hc hk w)]
    exact patch_bound B ho hP hp b hs ((loss_continuousOn B hc v).sub (loss_continuousOn B hc w))
  have h0 := hb 0 (fun t ht => by simpa using (h t ht).1)
  rw [show translated (patchMap P) 0 = patchMap P by
    exact ContinuousMap.ext fun x => add_zero _] at h0
  rw [mul_assoc]
  exact triple_abs (hb a (fun t ht => (h t ht).2.1)) (hb (-a) (fun t ht => (h t ht).2.2)) h0

theorem loss_lower (hO : MeasurableSet O) (hp : 0 < volume O)
    {G : Signal d} {G' : Fin d → Signal d} (hG : Smooth1 G G') (hn : ¬Flat G) (hg : (∫ x, G x) = 1)
    {H ε : ℝ} (hH : 0 < H) (hε : 0 < ε) :
    ∃ g, Box H g ∧ 0 < (∫ x, g x) ∧ (∫ x, g x) < ε ∧
    ∃ b > 0, ∀ f, Box H f → ∀ L : ℝ, 0 ≤ L → Slope f L →
      b ≤ lossDist B c O (field G f) (field G g) * (1+L)^2 := by
  obtain ⟨F,hfo,hF,hf,h⟩ := interior_sample B hO ho hp
  obtain ⟨δ,hδ,hsep⟩ := uniform_gap B hc hF h
  obtain ⟨P,a,hP,hp',ha,hk⟩ := patches B hF hf
  letI : CompactSpace P := isCompact_iff_compactSpace.mp hP
  letI : IsProbabilityMeasure (patchProb P) := patch_probability hP hp'
  obtain ⟨g,hb,hpos,hε',t,ht,gap⟩ := patch_obstruction (patchProb P) B (patchMap P) a
    (hfo.trans ho) hsep (fun x => hk x x.2) ha hδ hc hG hn hg hH hε
  have hq : 0 < volume.real P := ENNReal.toReal_pos hp'.ne' hP.measure_lt_top.ne
  let C := 5 * (Real.sqrt (volume.real P))⁻¹
  have hC : 0 < C := by unfold C; positivity
  refine ⟨g,hb,hpos,hε',t/C,by positivity,fun f hf L hl hs => (div_le_iff₀ hC).mpr ?_⟩
  rw [mul_comm _ C,← mul_assoc]
  exact (gap _ hf L hl hs).trans (mul_le_mul_of_nonneg_right (observation_bound B hc ho hP hp' a
    (fun k hk' => ⟨hfo (hk k hk').1,hfo (hk k hk').2.1,hfo (hk k hk').2.2⟩) _ _) (sq_nonneg _))

end BlochApprox.ND
