import BlochApprox.ND.Arc

/-! The exact two-component moment bound and its realization by arcs. -/
open MeasureTheory Set Filter Real UnitAddTorus
open scoped Topology ENNReal ComplexConjugate

noncomputable section
namespace BlochApprox.ND.Quartic

local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

variable {f : X → ℝ} {m : ℝ}

theorem wave_add (x y : X) : wave (x+y) = wave x * wave y := char_add _ _ _

theorem wave_sub (x y : X) : wave (x-y) = wave x * conj (wave y) := by
  have e : ‖wave y‖ = 1 := by simp [wave,mFourier,norm_prod,fourier_apply]
  have h := wave_add (x-y) y
  rw [sub_add_cancel] at h
  rw [h,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,e]
  simp

theorem c_sub (x y : X) : C₁ (x-y) = C₁ x * C₁ y + S₁ x * S₁ y := by
  simp [C₁,S₁,wave_sub,Complex.mul_re]

theorem projection (hf : Box 1 f) (x : X) :
    (∫ y, f y * C₁ (x-y)) = C₁ x * first f + S₁ x * second f := by
  have h (y : X) : f y * C₁ (x-y) = C₁ x * (f y * C₁ y) + S₁ x * (f y * S₁ y) := by
    rw [c_sub]; ring
  simp_rw [h]
  rw [integral_add ((int_mul_signal hf.integrable C₁).const_mul _)
    ((int_mul_signal hf.integrable S₁).const_mul _),integral_const_mul,integral_const_mul]
  rfl

theorem moment_bound (hf : Box 1 f) :
    first f ^ 2 + second f ^ 2 ≤ envelope (∫ x, f x) ^ 2 := by
  let z : ℂ := ⟨first f,second f⟩
  have he : ‖z‖ ^ 2 = first f ^ 2 + second f ^ 2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; simp [z,sq]
  rw [← he]
  by_cases hz : z = 0
  · simp [hz,sq_nonneg]
  let t := z.arg/(2*π)
  let x := pt t
  have hg : Box 1 (fun y => f (x-y)) :=
    ⟨hf.1.comp (measurable_const.sub measurable_id),fun y => hf.2 _⟩
  have hh := bathtub hg
  unfold first at hh
  rw [integral_sub_left_eq_self,← integral_sub_left_eq_self (fun y => f (x-y) * C₁ y) volume x] at hh
  simp only [sub_sub_cancel] at hh
  rw [projection hf] at hh
  have hp : 2*π*t = z.arg := by unfold t; field_simp
  unfold x at hh
  rw [c_pt,s_pt,hp,Complex.cos_arg hz,Complex.sin_arg] at hh
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  refine le_trans (le_of_eq ?_) hh
  change ‖z‖ = first f / ‖z‖ * first f + second f / ‖z‖ * second f
  field_simp
  nlinarith

theorem arc_exact (hm : m ∈ Icc (0:ℝ) 1) :
    first (arc m)^2 + second (arc m)^2 = envelope m ^ 2 := by
  have h := moment_bound (arc_box m)
  rw [arc_mass hm] at h
  exact le_antisymm h ((congrArg (· ^ 2) (arc_moment hm)).symm.le.trans
    (le_add_of_nonneg_right (sq_nonneg _)))

end BlochApprox.ND.Quartic
