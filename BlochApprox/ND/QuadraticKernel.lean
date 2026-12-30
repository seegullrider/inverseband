import BlochApprox.ND.Row

/-! Strict positivity of the averaged second variation follows from positivity
at every point of the middle patch, with no pairing of opposite modes. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

variable (B : BasisD d) (c : ℝ) {δ : ℝ} (hδ : 0 < δ)

/-- The coefficient of the quadratic term in the ground-state loss. -/
def quadratic (k : Mom d) (v : Signal d) :=
  origin (op v (reduced B c hδ k (op v (e d))))

theorem quadratic_series (k : Mom d) (v : Signal d) :
    HasSum (fun j => weight B c δ k j * ‖op v (e d) j‖^2) (quadratic B c hδ k v) := by
  let u := op v (e d)
  have he : quadratic B c hδ k v = (⟪u,reduced B c hδ k u⟫_ℂ).re := by
    unfold quadratic
    change (op v (reduced B c hδ k u) 0).re = _
    rw [← e_inner]
    exact congrArg Complex.re ((op_symmetric v (e d) (reduced B c hδ k u)).symm)
  rw [he]
  have h := Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) u (reduced B c hδ k u))
  apply h.congr_fun
  intro j
  symm
  change (⟪u j,reduced B c hδ k u j⟫_ℂ).re = weight B c δ k j * ‖u j‖^2
  rw [RCLike.inner_apply,reduced_apply,mul_assoc,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,← Complex.ofReal_mul,Complex.ofReal_re]

theorem quadratic_continuous (v : Signal d) :
    Continuous (fun k => quadratic B c hδ k v) :=
  origin.continuous.comp ((op v).continuous.comp (reduced_strong B c hδ (op v (e d))))

theorem quadratic_constant (k : Mom d) (a : ℝ) :
    quadratic B c hδ k (ContinuousMap.const (ND.Cell d) a) = 0 := by
  rw [quadratic,op_const,op_const]
  change ((a:ℂ) * (reduced B c hδ k ((a:ℂ) • e d) 0)).re = 0
  rw [reduced_zero,mul_zero,Complex.zero_re]

theorem quadratic_strict (hc : 0 < c) {k a : Mom d}
    (h₁ : Separated B c (k+a) δ) (h₂ : Separated B c (k+ -a) δ)
    (h₀ : Separated B c k δ) (ha : ∀ j : GridD d, j ≠ 0 → ⟪freq B j,a⟫_ℝ ≠ 0)
    (v : Signal d) (hv : ¬∃ r, v = ContinuousMap.const (ND.Cell d) r) :
    0 < quadratic B c hδ (k+a) v + quadratic B c hδ (k+ -a) v - 2 * quadratic B c hδ k v := by
  have h := ((quadratic_series B c hδ (k+a) v).add (quadratic_series B c hδ (k+ -a) v)).sub
    ((quadratic_series B c hδ k v).mul_left 2)
  have hw (j : GridD d) (hj : j ≠ 0) : 2 * weight B c δ k j <
      weight B c δ (k+a) j + weight B c δ (k+ -a) j := by
    rw [weight_eq B c h₀ hj,weight_eq B c h₁ hj,weight_eq B c h₂ hj]
    exact reciprocal_strict B hc hδ h₁ h₂ hj (ha j hj)
  obtain ⟨j,hj,hv'⟩ : ∃ j : GridD d, j ≠ 0 ∧ op v (e d) j ≠ 0 := by
    by_contra! h
    exact hv (flat_of_no_mode v h)
  rw [← h.tsum_eq]
  apply h.summable.tsum_pos _ j
  · simp only [Pi.sub_apply, Pi.add_apply]
    linarith only [mul_lt_mul_of_pos_right (hw j hj) (sq_pos_of_pos (norm_pos_iff.mpr hv'))]
  intro i
  simp only [Pi.sub_apply,Pi.add_apply]
  by_cases hi : i = 0
  · simp [hi,weight]
  linarith only [mul_le_mul_of_nonneg_right (hw i hi).le (sq_nonneg ‖op v (e d) i‖)]

end BlochApprox.ND
