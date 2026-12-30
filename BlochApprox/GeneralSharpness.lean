import BlochApprox.GeneralObstruction
import BlochApprox.TargetEquivalence

/-! Sharp approximation of Gaussian-smoothed Bloch profiles by Fourier polynomials.
The same witness works at all cutoff orders and for all positive band counts.
Neither a nondegeneracy assumption on the bands nor a prescribed lattice is used. -/

open Filter Asymptotics
open scoped Topology

noncomputable section

namespace BlochApprox.Harmonics.Many

variable (B : Momentum ≃L[ℝ] Momentum) {c M σ : ℝ}
    (hc : 0 < c) (hM : 0 < M) (hσ : 0 < σ)

include hc hM hσ in
/-- One witness arbitrarily close in L¹ to the constant source +M.
The lower bound is uniform in the candidate and the cutoff. -/
theorem general_sandwich {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : BoundedCellSource M) (a : ℝ), 0 < Response.mass V ∧ Response.mass V < ε ∧
      0 < a ∧ ∀ N : ℕ, 0 < N →
      (∀ p : ℕ, a / Real.sqrt N / ((p:ℝ)+1)^2 ≤ bestFit B hc hσ N V p ∧
        bestFit B hc hσ N V p ≤ worstFit B hc hσ M N p ∧
        worstFit B hc hσ M N p = worst B (c := c) hσ M N p ∧
        worst B (c := c) hσ M N p ≤ upper B M σ / ((p:ℝ)+2)^2) ∧
      IsTheta atTop (bestFit B hc hσ N V) (fun p => 1/(p:ℝ)^2) ∧
      IsTheta atTop (worstFit B hc hσ M N) (fun p => 1/(p:ℝ)^2) ∧
      IsTheta atTop (worst B (c := c) hσ M N) (fun p => 1/(p:ℝ)^2) := by
  obtain ⟨V,a,hm,hm',ha,hl⟩ := Response.obstruction B hc hM hσ hε
  refine ⟨V,a,hm,hm',ha,fun N hN => ⟨fun p => ?_,lift_theta B hc hσ hN V ha hl⟩⟩
  have h := chain B hc hσ hN V p
  exact ⟨lift_lower B hc hσ hN V hl p,h.1,
    (worst_eq_worstFit B hc hσ hM.le hN p).symm,h.2.2⟩

include hc hM hσ in
/-- Sharp rates for the full profile image and for the difference
of distance functions on the ambient L² space. -/
theorem general_theta {N : ℕ} (hN : 0 < N) :
    IsTheta atTop (worstFit B hc hσ M N) (fun p => 1/(p:ℝ)^2) ∧
    IsTheta atTop (worst B (c := c) hσ M N) (fun p => 1/(p:ℝ)^2) := by
  obtain ⟨_,_,_,_,_,h⟩ := general_sandwich B hc hM hσ zero_lt_one
  exact (h N hN).2.2

end BlochApprox.Harmonics.Many

#print axioms BlochApprox.Harmonics.Many.general_sandwich
#print axioms BlochApprox.Harmonics.Many.general_theta
