import BlochApprox.ND.Tensor

/-! Coordinate reflections preserve the tensor kernel and Haar measure. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

noncomputable section
namespace BlochApprox.ND

variable {d : ℕ} {H M : ℝ}

def reflect (i : Fin d) (x : Cell d) : Cell d := fun j => if j = i then -x j else x j

theorem reflect_continuous (i : Fin d) : Continuous (reflect i) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · simpa [reflect,h] using (continuous_apply i : Continuous (fun x : Cell d => x i)).neg
  · simpa [reflect,h] using (continuous_apply j : Continuous (fun x : Cell d => x j))

theorem reflect_preserving (i : Fin d) :
    MeasurePreserving (reflect i) volume volume := by
  haveI : Measure.IsNegInvariant (volume : Measure UnitAddCircle) :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
  rw [volume_pi]
  refine measurePreserving_pi (f := fun j => fun t : UnitAddCircle => if j = i then -t else t)
    _ _ ?_
  intro j
  by_cases hj : j = i
  · simpa [hj] using Measure.measurePreserving_neg (volume : Measure UnitAddCircle)
  · simpa [hj] using MeasurePreserving.id (volume : Measure UnitAddCircle)

theorem reflect_integral (i : Fin d) (f : Cell d → ℝ) :
    (∫ x, f (reflect i x)) = ∫ x, f x := by
  have hi : Function.Involutive (reflect i) := by
    intro x
    ext j
    by_cases hj : j = i <;> simp [reflect,hj]
  let e : Cell d ≃ₜ Cell d :=
    ⟨hi.toPerm,reflect_continuous i,reflect_continuous i⟩
  exact (reflect_preserving i).integral_comp e.measurableEmbedding f

theorem tensor_reflect (p : ℕ) (i : Fin d) (x : Cell d) :
    tensor d p (reflect i x) = tensor d p x := by
  rw [tensor_apply,tensor_apply]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  by_cases h : j = i <;> simp [reflect,h,density_even]

def step (s : Finset (Fin d)) (y : Cell d) : Cell d := ∑ i ∈ s, axis i (-y i)

theorem step_all (y : Cell d) : step Finset.univ y = -y := by
  ext j
  simp [step,Finset.sum_apply,axis,Pi.single_apply]

theorem step_continuous (s : Finset (Fin d)) : Continuous (step s) :=
  continuous_finset_sum _ fun i _ => (axis_continuous i).comp (continuous_apply i).neg

theorem step_pair {s : Finset (Fin d)} {i : Fin d} (hi : i ∉ s) (y : Cell d) :
    step (insert i s) (reflect i y) = step s y + axis i (y i) ∧
    step (insert i s) y = step s y + axis i (-y i) := by
  have e : step s (reflect i y) = step s y := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [reflect,show j ≠ i by rintro rfl; exact hi hj]
  unfold step at *
  rw [Finset.sum_insert hi,Finset.sum_insert hi,e]
  simp [reflect,add_comm]

end BlochApprox.ND
