import BlochApprox.BlochKinetic
import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.SpecificLimits.Normed

/-! A compact inverse for the shifted full plane-wave operator. -/

open Set
open scoped ENNReal BigOperators InnerProductSpace ComplexConjugate

noncomputable section

namespace BlochApprox.Harmonics

variable {dim : ℕ}

local instance instBlochResolventLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

def diagonal (d : GridD dim → ℝ) (A : ℝ) (hA : 0 ≤ A) (hd : ∀ m, |d m| ≤ A) :
    (Modes dim) →L[ℂ] Modes dim := by
  let f (v : Modes dim) : Modes dim := ⟨mulCoeffs d v, mem_coeff_of_pointwise_le
    ((A : ℂ) • v) (fun m => by
      change ‖(d m : ℂ) * v m‖ ≤ ‖(A : ℂ) * v m‖
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA]
      exact mul_le_mul_of_nonneg_right (hd m) (norm_nonneg _))⟩
  have hnorm (v : Modes dim) : ‖f v‖ ≤ A * ‖v‖ := by
    have h := coeff_norm_le_of_pointwise_le (f v) ((A : ℂ) • v) (fun m => by
      change ‖(d m : ℂ) * v m‖ ≤ ‖(A : ℂ) * v m‖
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA]
      exact mul_le_mul_of_nonneg_right (hd m) (norm_nonneg _))
    simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hA] using h
  exact LinearMap.mkContinuous
    { toFun := f
      map_add' := fun u v => by
        apply Subtype.ext
        funext m
        change (d m : ℂ) * (u m + v m) = (d m : ℂ) * u m + (d m : ℂ) * v m
        ring
      map_smul' := fun c v => by
        apply Subtype.ext
        funext m
        change (d m : ℂ) * (c * v m) = c * ((d m : ℂ) * v m)
        ring } A hnorm

theorem diagonal_apply (d : GridD dim → ℝ) (A : ℝ) (hA : 0 ≤ A) (hd : ∀ m, |d m| ≤ A)
    (v : Modes dim) (m : GridD dim) :
    diagonal d A hA hd v m = (d m : ℂ) * v m := rfl

theorem diagonal_norm_le (d : GridD dim → ℝ) (A : ℝ) (hA : 0 ≤ A) (hd : ∀ m, |d m| ≤ A) :
    ‖diagonal d A hA hd‖ ≤ A := by
  apply ContinuousLinearMap.opNorm_le_bound _ hA
  intro v
  have h := coeff_norm_le_of_pointwise_le (diagonal d A hA hd v) ((A : ℂ) • v) (fun m => by
    rw [diagonal_apply]
    change ‖(d m : ℂ) * v m‖ ≤ ‖(A : ℂ) * v m‖
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA]
    exact mul_le_mul_of_nonneg_right (hd m) (norm_nonneg _))
  simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hA] using h

private theorem inverse_diag_bound {s : ℝ} (hs : 1 ≤ s) (e : ℝ) (he : 0 ≤ e) :
    |(e + s)⁻¹| ≤ s⁻¹ := by
  have hp : 0 < s := by linarith
  rw [abs_of_nonneg (inv_nonneg.2 (by linarith))]
  exact (inv_le_inv₀ (by linarith) hp).2 (by linarith)

private def freeInverse (e : GridD dim → ℝ) (he : ∀ m, 0 ≤ e m) (s : ℝ) (hs : 1 ≤ s) :
    (Modes dim) →L[ℂ] Modes dim :=
  diagonal (fun m => (e m + s)⁻¹) s⁻¹ (inv_nonneg.2 (by linarith))
    (fun m => inverse_diag_bound hs _ (he m))

private theorem freeInverse_apply (e : GridD dim → ℝ) (he : ∀ m, 0 ≤ e m) (s : ℝ) (hs : 1 ≤ s)
    (v : Modes dim) (m : GridD dim) :
    freeInverse e he s hs v m = ((e m + s : ℝ) : ℂ)⁻¹ * v m := by
  rw [freeInverse, diagonal_apply, Complex.ofReal_inv]

private theorem freeInverse_norm_le (e : GridD dim → ℝ) (he : ∀ m, 0 ≤ e m) (s : ℝ) (hs : 1 ≤ s) :
    ‖freeInverse e he s hs‖ ≤ s⁻¹ := diagonal_norm_le _ _ _ _

private theorem freeInverse_compact (e : GridD dim → ℝ) (he : ∀ m, 0 ≤ e m)
    (hf : ∀ A : ℝ, {m | e m ≤ A}.Finite) (s : ℝ) (hs : 1 ≤ s) :
    IsCompactOperator (freeInverse e he s hs) := by
  let D := freeInverse e he s hs
  have hnorm : ‖D‖ ≤ 1 := (freeInverse_norm_le e he s hs).trans
    (by simpa using (inv_le_inv₀ (show (0 : ℝ) < s by linarith) (show 0 < (1 : ℝ) by norm_num)).2 hs)
  have hc := fourierEnergyBall_compactClosure e 1 zero_le_one he hf
  refine (isCompactOperator_iff_image_closedBall_subset_compact D.toLinearMap (show (0 : ℝ) < 1 by norm_num)).2
    ⟨_, hc, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hvn : ‖v‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
  apply subset_closure
  refine ⟨(D.le_opNorm v).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hnorm).trans hvn), fun S => ?_⟩
  have hpoint (m : GridD dim) : e m * ‖D v m‖ ^ 2 ≤ ‖v m‖ ^ 2 := by
    have hp : 0 < e m + s := by linarith [he m]
    have hsplit : e m ≤ (e m + s) ^ 2 := by
      have h₁ : 1 ≤ e m + s := by linarith [he m]
      nlinarith only [he m, hs, h₁, mul_nonneg (sub_nonneg.2 h₁) hp.le]
    rw [freeInverse_apply e he s hs, ← Complex.ofReal_inv, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hp.le), mul_pow]
    rw [← mul_assoc]
    apply mul_le_of_le_one_left (sq_nonneg _)
    rw [inv_pow, ← div_eq_mul_inv]
    exact (div_le_one (by positivity)).2 hsplit
  refine (Finset.sum_le_sum (fun m _ => hpoint m)).trans
    (((coeff_summable_sq v).sum_le_tsum S (fun _ _ => sq_nonneg _)).trans ?_)
  rw [← coeff_norm_sq]
  simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg _) zero_le_one).2 hvn

/-- The inverse of the positive shift of the diagonal kinetic operator
plus any bounded potential is compact. The coordinate identity uniquely
specifies the inverse for every right-hand side. -/
theorem compact_shifted_inverse (e : GridD dim → ℝ) (he : ∀ m, 0 ≤ e m)
    (hf : ∀ A : ℝ, {m | e m ≤ A}.Finite) (B : Modes dim →L[ℂ] Modes dim)
    (s : ℝ) (hs : 1 ≤ s) (hsB : ‖B‖ < s) :
    ∃ R : Modes dim →L[ℂ] Modes dim, IsCompactOperator R ∧
      ∀ u v, R u = v ↔ ∀ m, ((e m + s : ℝ) : ℂ) * v m + B v m = u m := by
  let D := freeInverse e he s hs
  let A : Modes dim →L[ℂ] Modes dim := 1 + B * D
  have hsmall : ‖-(B * D)‖ < 1 := by
    rw [norm_neg]
    refine (norm_mul_le B D).trans_lt ?_
    refine (mul_le_mul_of_nonneg_left (freeInverse_norm_le e he s hs) (norm_nonneg _)).trans_lt ?_
    rw [← div_eq_mul_inv, div_lt_one (by linarith)]
    exact hsB
  have hunit : IsUnit A := by simpa only [A, sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hsmall
  obtain ⟨a, ha⟩ := hunit
  let C : Modes dim →L[ℂ] Modes dim := (↑a⁻¹ : Modes dim →L[ℂ] Modes dim)
  have hac : A * C = 1 := by rw [← ha]; exact a.mul_inv
  have hca : C * A = 1 := by rw [← ha]; exact a.inv_mul
  refine ⟨D * C, (freeInverse_compact e he hf s hs).comp_clm C, fun u v => ?_⟩
  constructor
  · intro hv m
    have hv' : D (C u) = v := hv
    have heq : A (C u) = u := congrArg (fun T : Modes dim →L[ℂ] Modes dim => T u) hac
    have hz := congrArg (fun z : Modes dim => z m) heq
    change (C u) m + (B (D (C u))) m = u m at hz
    rw [hv'] at hz
    have hm : ((e m + s : ℝ) : ℂ) * v m = (C u) m := by
      rw [← hv', freeInverse_apply e he s hs, ← mul_assoc, mul_inv_cancel₀, one_mul]
      exact_mod_cast (show e m + s ≠ 0 by linarith [he m])
    rw [hm, hz]
  · intro hv
    let z := u - B v
    have hz : D z = v := by
      apply Subtype.ext
      funext m
      have hs' : ((e m + s : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (show e m + s ≠ 0 by linarith [he m])
      change D z m = v m
      rw [freeInverse_apply e he s hs]
      have h : z m = ((e m + s : ℝ) : ℂ) * v m := by
        change u m - B v m = _
        linear_combination -(hv m)
      rw [h, ← mul_assoc, inv_mul_cancel₀ hs', one_mul]
    have haz : A z = u := by
      change z + B (D z) = u
      rw [hz, show z = u - B v from rfl, sub_add_cancel]
    have hcz : C (A z) = z := congrArg (fun T : Modes dim →L[ℂ] Modes dim => T z) hca
    change D (C u) = v
    rw [← haz, hcz, hz]

theorem compact_symmetric_shifted_inverse (e : GridD dim → ℝ) (he : ∀ m, 0 ≤ e m)
    (hf : ∀ A : ℝ, {m | e m ≤ A}.Finite) (B : Modes dim →L[ℂ] Modes dim)
    (hB : B.toLinearMap.IsSymmetric) (s : ℝ) (hs : 1 ≤ s) (hsB : ‖B‖ < s) :
    ∃ R : Modes dim →L[ℂ] Modes dim, IsCompactOperator R ∧ R.toLinearMap.IsSymmetric ∧
      ∀ u v, R u = v ↔ ∀ m, ((e m + s : ℝ) : ℂ) * v m + B v m = u m := by
  obtain ⟨R, hc, hR⟩ := compact_shifted_inverse e he hf B s hs hsB
  refine ⟨R, hc, ?_, hR⟩
  intro x y
  have hx := (hR x (R x)).1 rfl
  have hy := (hR y (R y)).1 rfl
  have hform : ⟪R x, y - B (R y)⟫_ℂ = ⟪x - B (R x), R y⟫_ℂ := by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro j
    have hxe : (x - B (R x)) j = ((e j + s : ℝ) : ℂ) * (R x) j := by
      change x j - B (R x) j = _
      linear_combination -(hx j)
    have hye : (y - B (R y)) j = ((e j + s : ℝ) : ℂ) * (R y) j := by
      change y j - B (R y) j = _
      linear_combination -(hy j)
    rw [hxe, hye, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  change ⟪R x, y⟫_ℂ = ⟪x, R y⟫_ℂ
  rw [inner_sub_right, inner_sub_left] at hform
  have hb : ⟪B (R x), R y⟫_ℂ = ⟪R x, B (R y)⟫_ℂ := hB (R x) (R y)
  rw [hb] at hform
  exact sub_left_inj.1 hform

end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.compact_shifted_inverse
#print axioms BlochApprox.Harmonics.compact_symmetric_shifted_inverse
