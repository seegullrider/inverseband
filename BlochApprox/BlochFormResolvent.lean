import BlochApprox.BlochVariational
import BlochApprox.PositiveCompact

/-! The verified compact inverse represents the same quadratic form on its full domain. -/

open MeasureTheory Set
open scoped ENNReal BigOperators InnerProductSpace ComplexConjugate

noncomputable section

namespace BlochApprox.Harmonics

variable {dim : ℕ}

variable {P : Type*} [NormedAddCommGroup P]

def shiftedKineticLinear (G : GridD dim → P) (k : P) : kineticFormDomain G →ₗ[ℂ] Modes dim where
  toFun := shiftedKineticVector G k
  map_add' := fun u v => by
    apply Subtype.ext
    funext m
    change (‖G m + k‖ : ℂ) * ((u : Modes dim) m + (v : Modes dim) m) =
      (‖G m + k‖ : ℂ) * (u : Modes dim) m + (‖G m + k‖ : ℂ) * (v : Modes dim) m
    ring
  map_smul' := fun a u => by
    apply Subtype.ext
    funext m
    change (‖G m + k‖ : ℂ) * (a * (u : Modes dim) m) =
      a * ((‖G m + k‖ : ℂ) * (u : Modes dim) m)
    ring

section RealForm

attribute [local instance] InnerProductSpace.rclikeToReal

private def transportedInner {D : Type*} [AddCommGroup D] [Module ℂ D]
    (L J : D →ₗ[ℂ] Modes dim) : LinearMap.BilinForm ℝ D :=
  LinearMap.mk₂ ℝ (fun x y => ⟪L x, J y⟫_ℝ)
    (fun x y z => by dsimp only; rw [map_add, inner_add_left])
    (fun r x y => by
      have h : L (r • x) = r • L x := (L.restrictScalars ℝ).map_smul r x
      dsimp only
      rw [h, inner_smul_left_eq_smul])
    (fun x y z => by dsimp only; rw [map_add, inner_add_right])
    (fun r x y => by
      have h : J (r • y) = r • J y := (J.restrictScalars ℝ).map_smul r y
      dsimp only
      rw [h, inner_smul_right_eq_smul])

/-- Shifted Bloch form on the entire weighted coefficient space. -/
def shiftedBlochForm (G : GridD dim → P) (k : P) (c s : ℝ)
    (B : Modes dim →L[ℂ] Modes dim) : LinearMap.BilinForm ℝ (kineticFormDomain G) :=
  let D := (kineticFormDomain G).subtype
  let K := shiftedKineticLinear G k
  c • transportedInner K K + transportedInner D (B.toLinearMap.comp D) + s • transportedInner D D

theorem shiftedBlochForm_apply (G : GridD dim → P) (k : P) (c s : ℝ)
    (B : Modes dim →L[ℂ] Modes dim) (v w : kineticFormDomain G) :
    shiftedBlochForm G k c s B v w =
      c * (⟪shiftedKineticVector G k v, shiftedKineticVector G k w⟫_ℂ).re +
        (⟪(v : Modes dim), B w⟫_ℂ).re +
        s * (⟪(v : Modes dim), (w : Modes dim)⟫_ℂ).re := rfl

theorem shiftedBlochForm_symm (G : GridD dim → P) (k : P) (c s : ℝ)
    (B : Modes dim →L[ℂ] Modes dim) (hB : B.toLinearMap.IsSymmetric) :
    (shiftedBlochForm G k c s B).IsSymm := by
  intro v w
  simp only [shiftedBlochForm_apply, RingHom.id_apply]
  have h (x y : Modes dim) : (⟪x, y⟫_ℂ).re = (⟪y, x⟫_ℂ).re := by
    rw [← inner_conj_symm y x, Complex.conj_re]
  rw [h (shiftedKineticVector G k v), h (v : Modes dim) (w : Modes dim),
    ← show ⟪B v, (w : Modes dim)⟫_ℂ = ⟪(v : Modes dim), B w⟫_ℂ from hB v w,
    h (B v)]

theorem shiftedBlochForm_diagonal (G : GridD dim → P) (k : P) (c s : ℝ)
    (B : Modes dim →L[ℂ] Modes dim) (v : kineticFormDomain G) :
    shiftedBlochForm G k c s B v v =
      kineticForm G c k v + (⟪(v : Modes dim), B v⟫_ℂ).re + s * ‖(v : Modes dim)‖ ^ 2 := by
  have he (z : Modes dim) : (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 :=
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) z).symm
  rw [shiftedBlochForm_apply, kineticForm, he, he]

theorem shiftedBlochForm_coercive (G : GridD dim → P) (k : P) {c s : ℝ} (hc : 0 ≤ c)
    (B : Modes dim →L[ℂ] Modes dim) (hs : ‖B‖ + 1 ≤ s) (v : kineticFormDomain G) :
    ‖(v : Modes dim)‖ ^ 2 ≤ shiftedBlochForm G k c s B v v := by
  have h := reInner_op_le (-B) (v : Modes dim)
  rw [ContinuousLinearMap.neg_apply, inner_neg_right, Complex.neg_re, norm_neg] at h
  rw [shiftedBlochForm_diagonal, kineticForm]
  have h₁ := mul_le_mul_of_nonneg_right hs (sq_nonneg ‖(v : Modes dim)‖)
  nlinarith only [h, h₁, mul_nonneg hc (sq_nonneg ‖shiftedKineticVector G k v‖)]

end RealForm

/-- The resolvent equation makes its image belong to the full form domain. -/
theorem in_formDomain_of_resolvent_rows (G : GridD dim → P) (k : P) {c s : ℝ}
    (hc : 0 < c) (hs : 0 ≤ s) (v w : Modes dim)
    (h : ∀ m, ((c * ‖G m + k‖ ^ 2 + s : ℝ) : ℂ) * v m = w m) :
    v ∈ kineticFormDomain G := by
  change Memℓp (mulCoeffs (fun m => ‖G m‖) v) 2
  have hmajor := ((((coeff_summable_sq v).mul_left ((1 + ‖k‖) ^ 2)).add
    ((coeff_summable_sq w).mul_left (c⁻¹ ^ 2))).mul_left 2)
  apply memℓp_gen
  rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num]
  simp only [Real.rpow_two]
  apply hmajor.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m => ?_)
  have hw : ‖w m‖ = (c * ‖G m + k‖ ^ 2 + s) * ‖v m‖ := by
    rw [← h m, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have ht : ‖G m‖ ≤ ‖G m + k‖ + ‖k‖ := by
    have hz := norm_add_le (G m + k) (-k)
    rwa [add_neg_cancel_right, norm_neg] at hz
  have hl : ‖G m‖ ≤ (1 + ‖k‖) + ‖G m + k‖ ^ 2 := by
    nlinarith only [ht, sq_nonneg (‖G m + k‖ - 1)]
  have hwp : ‖G m + k‖ ^ 2 * ‖v m‖ ≤ c⁻¹ * ‖w m‖ := by
    apply (le_inv_mul_iff₀ hc).2
    rw [hw, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hs) (norm_nonneg _)
  have hm : ‖G m‖ * ‖v m‖ ≤ (1 + ‖k‖) * ‖v m‖ + c⁻¹ * ‖w m‖ := by
    have h₁ := mul_le_mul_of_nonneg_right hl (norm_nonneg (v m))
    rw [add_mul] at h₁
    linarith
  unfold mulCoeffs
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hsq := (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (by positivity)).2 hm
  dsimp
  nlinarith only [hsq, sq_nonneg ((1 + ‖k‖) * ‖v m‖ - c⁻¹ * ‖w m‖)]

theorem shiftedBlochForm_of_rows (G : GridD dim → P) (k : P) (c s : ℝ)
    (B : Modes dim →L[ℂ] Modes dim) (v w : kineticFormDomain G) (z : Modes dim)
    (h : ∀ m, ((c * ‖G m + k‖ ^ 2 + s : ℝ) : ℂ) * (w : Modes dim) m + B w m = z m) :
    shiftedBlochForm G k c s B v w = (⟪(v : Modes dim), z⟫_ℂ).re := by
  let u : Modes dim := z - B w - (s : ℂ) • (w : Modes dim)
  have hi : (c : ℂ) * ⟪shiftedKineticVector G k v, shiftedKineticVector G k w⟫_ℂ =
      ⟪(v : Modes dim), u⟫_ℂ := by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_mul_left]
    apply tsum_congr
    intro m
    have hu : u m = (c : ℂ) * (‖G m + k‖ : ℂ)^2 * (w : Modes dim) m := by
      change z m - B w m - (s : ℂ) * (w : Modes dim) m = _
      rw [← h m]
      push_cast
      ring
    simp only [RCLike.inner_apply, shiftedKineticVector_apply, hu, map_mul, Complex.conj_ofReal]
    ring
  have h : (⟪(v : Modes dim), z⟫_ℂ).re =
      (⟪(v : Modes dim), u⟫_ℂ).re + (⟪(v : Modes dim), B w⟫_ℂ).re +
        s * (⟪(v : Modes dim), (w : Modes dim)⟫_ℂ).re := by
    dsimp [u]
    rw [inner_sub_right, inner_sub_right, inner_smul_right_eq_smul]
    simp only [Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [shiftedBlochForm_apply, h, ← hi]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.shiftedBlochForm_of_rows
