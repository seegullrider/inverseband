import BlochApprox.ResponseBase

/-! Free kinetic energy difference and its scaled reciprocal off the zero mode. -/

open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section
namespace BlochApprox.Harmonics.Response

local instance instResponsePatchPositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instResponsePatchLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

def kinetic (B : Momentum ≃L[ℝ] Momentum) (c : ℝ) (k : Momentum) (j : Grid) :=
  c*(‖reciprocalVector B j + k‖^2 - ‖k‖^2)

def invGap (B : Momentum ≃L[ℝ] Momentum) (c d : ℝ) (k : Momentum) (j : Grid) :=
  if j = 0 then 1 else d / kinetic B c k j

end BlochApprox.Harmonics.Response
