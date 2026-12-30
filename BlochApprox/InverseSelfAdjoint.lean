import BlochApprox.BlochResolvent
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! The densely defined inverse of an injective symmetric bounded map. -/

open Set
open scoped InnerProductSpace

noncomputable section

namespace BlochApprox.Harmonics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def inversePMap (R : E →L[ℂ] E) (hi : Function.Injective R) : E →ₗ.[ℂ] E where
  domain := LinearMap.range R.toLinearMap
  toFun := (LinearEquiv.ofInjective R.toLinearMap hi).symm.toLinearMap

theorem inversePMap_left (R : E →L[ℂ] E) (hi : Function.Injective R)
    (x : (inversePMap R hi).domain) : R (inversePMap R hi x) = x :=
  congrArg Subtype.val ((LinearEquiv.ofInjective R.toLinearMap hi).apply_symm_apply x)

theorem inversePMap_right (R : E →L[ℂ] E) (hi : Function.Injective R) (u : E) :
    inversePMap R hi ⟨R u, LinearMap.mem_range_self _ u⟩ = u :=
  (LinearEquiv.ofInjective R.toLinearMap hi).symm_apply_apply u

/-- Nonzero eigenvalues of the bounded inverse give exactly the reciprocal
eigenvalues of the densely defined operator, with the same eigenvectors. -/
theorem inversePMap_eigenpair_iff (R : E →L[ℂ] E) (hi : Function.Injective R)
    (u : E) {r : ℂ} (hr : r ≠ 0) :
    R u = r • u ↔
      ∃ v : (inversePMap R hi).domain, (v : E) = u ∧ inversePMap R hi v = r⁻¹ • u := by
  constructor
  · intro h
    have hu : R (r⁻¹ • u) = u := by
      rw [map_smul, h, smul_smul, inv_mul_cancel₀ hr, one_smul]
    exact ⟨⟨R (r⁻¹ • u), LinearMap.mem_range_self _ _⟩, hu,
      inversePMap_right R hi (r⁻¹ • u)⟩
  · rintro ⟨v, hv, hh⟩
    have h := inversePMap_left R hi v
    rw [hh, map_smul, hv] at h
    calc
      R u = r • (r⁻¹ • R u) := by rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
      _ = r • u := by rw [h]

variable [CompleteSpace E]

theorem inversePMap_selfAdjoint (R : E →L[ℂ] E) (hi : Function.Injective R)
    (hs : R.toLinearMap.IsSymmetric) : IsSelfAdjoint (inversePMap R hi) := by
  have ho : (LinearMap.range R.toLinearMap)ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hp := hx (R (R x)) (LinearMap.mem_range_self _ (R x))
    rw [show ⟪R (R x), x⟫_ℂ = ⟪R x, R x⟫_ℂ from hs (R x) x] at hp
    exact (Submodule.mem_bot ℂ).2 (hi ((inner_self_eq_zero.1 hp).trans (map_zero R).symm))
  have hd : Dense ((inversePMap R hi).domain : Set E) := by
    rw [dense_iff_closure_eq]
    change ((LinearMap.range R.toLinearMap).topologicalClosure : Set E) = univ
    rw [← Submodule.orthogonal_orthogonal_eq_closure, ho, Submodule.bot_orthogonal_eq_top]
    rfl
  let H := inversePMap R hi
  have hform : H.IsFormalAdjoint H := by
    intro x y
    have h : ⟪R (H x), H y⟫_ℂ = ⟪H x, R (H y)⟫_ℂ := hs (H x) (H y)
    rw [inversePMap_left R hi x, inversePMap_left R hi y] at h
    exact h.symm
  have hL : H ≤ H.adjoint := LinearPMap.IsFormalAdjoint.le_adjoint hd hform
  have hico (x : H.adjoint.domain) : R (H.adjoint x) = (x : E) := by
    apply ext_inner_right ℂ
    intro v
    let y : H.domain := ⟨R v, LinearMap.mem_range_self _ v⟩
    have h := LinearPMap.adjoint_isFormalAdjoint hd x y
    calc
      ⟪R (H.adjoint x), v⟫_ℂ = ⟪H.adjoint x, R v⟫_ℂ := hs (H.adjoint x) v
      _ = ⟪(x : E), H y⟫_ℂ := h
      _ = ⟪(x : E), v⟫_ℂ := by
        have hy : H y = v := inversePMap_right R hi v
        rw [hy]
  have hR : H.adjoint ≤ H := by
    refine ⟨fun x hx => ⟨H.adjoint ⟨x, hx⟩, hico ⟨x, hx⟩⟩, ?_⟩
    intro x y he
    apply hi
    rw [hico x, inversePMap_left R hi y, he]
  exact LinearPMap.isSelfAdjoint_def.2 (le_antisymm hR hL)

end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.inversePMap_selfAdjoint
#print axioms BlochApprox.Harmonics.inversePMap_eigenpair_iff
