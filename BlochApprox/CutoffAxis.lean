import BlochApprox.GaussianProfiles

open MeasureTheory Set Filter
open scoped ENNReal ComplexConjugate BigOperators

noncomputable section

namespace BlochApprox.Harmonics.Bernstein

local instance instCutoffAxisPositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instCutoffAxisLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

def axis (i : Bool) (t : UnitCircle) : Cell := if i then (0,t) else (t,0)

def freq (i : Bool) (m : ℤ × ℤ) : ℤ := if i then m.2 else m.1

@[simp] theorem axis_zero (i : Bool) : axis i 0 = 0 := by
  cases i <;> rfl

theorem axis_add (i : Bool) (s t : UnitCircle) : axis i (s+t) = axis i s + axis i t := by
  cases i <;> simp [axis]

theorem axis_continuous (i : Bool) : Continuous (axis i) := by
  cases i
  · exact continuous_id.prodMk continuous_const
  · exact continuous_const.prodMk continuous_id

@[simp] theorem cellCharacter_axis (m : ℤ × ℤ) (i : Bool) (t : UnitCircle) :
    cellCharacter m (axis i t) = fourier (freq i m) t := by
  cases i <;> simp [cellCharacter, axis, freq, fourier_eval_zero]

end BlochApprox.Harmonics.Bernstein

#print axioms BlochApprox.Harmonics.Bernstein.cellCharacter_axis
