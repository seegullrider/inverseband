import BlochApprox.GroundScaled

/-! Patch averages of the scaled first-band deficit. -/

open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology
noncomputable section

namespace BlochApprox.Harmonics.Response

def meanOn {B : Momentum ≃L[ℝ] Momentum} (S : Set (BrillouinZone B))
    (f : BrillouinZone B → ℝ) :=
  (∫ k in S, f k ∂brillouinMeasure B) / (brillouinMeasure B).real S

def avg (B : Momentum ≃L[ℝ] Momentum) (c d : ℝ) {σ M : ℝ} (hσ : 0 < σ)
    (S : Set (BrillouinZone B)) (U : BoundedCellSource M) :=
  meanOn S (loss B c d hσ U)

theorem continuous_loss (B : Momentum ≃L[ℝ] Momentum) {c : ℝ} (d : ℝ) {σ M : ℝ}
    (hc : 0 < c) (hσ : 0 < σ) (U : BoundedCellSource M) :
    Continuous (loss B c d hσ U) :=
  (((continuous_const.mul (continuous_subtype_val.norm.pow 2)).add continuous_const).sub
    (Many.band_continuous B hc hσ U (0:Fin 1))).div_const d

end BlochApprox.Harmonics.Response

#print axioms BlochApprox.Harmonics.Response.continuous_loss
