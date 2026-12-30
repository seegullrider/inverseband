import BlochApprox.BlochMultiplication
import BlochApprox.InverseSelfAdjoint

/-! The self-adjoint, compact-resolvent operator of the actual torus model. -/

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

namespace BlochApprox.Harmonics

def coefficientMultiplication (U : Cell → ℝ) (hU : Measurable U) {M : ℝ}
    (hcap : ∀ x, ‖U x‖ ≤ M) : CoeffSpace →L[ℂ] CoeffSpace :=
  cellFourierTransform.toLinearIsometry.toContinuousLinearMap.comp
    ((waveMultiplication U hU hcap).comp
      cellFourierTransform.symm.toLinearIsometry.toContinuousLinearMap)

theorem coefficientMultiplication_symmetric (U : Cell → ℝ) (hU : Measurable U) {M : ℝ}
    (hcap : ∀ x, ‖U x‖ ≤ M) :
    (coefficientMultiplication U hU hcap).toLinearMap.IsSymmetric := by
  intro v w
  change ⟪coefficientMultiplication U hU hcap v, w⟫_ℂ =
    ⟪v, coefficientMultiplication U hU hcap w⟫_ℂ
  rw [← cellFourierTransform.symm.inner_map_map
    ((coefficientMultiplication U hU hcap) v) w,
    ← cellFourierTransform.symm.inner_map_map v ((coefficientMultiplication U hU hcap) w)]
  have h (z : CoeffSpace) : cellFourierTransform.symm (coefficientMultiplication U hU hcap z) =
      waveMultiplication U hU hcap (cellFourierTransform.symm z) := by
    change cellFourierTransform.symm (cellFourierTransform
      (waveMultiplication U hU hcap (cellFourierTransform.symm z))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  rw [h, h]
  exact waveMultiplication_symmetric U hU hcap _ _

theorem coefficientMultiplication_rayleigh (U : Cell → ℝ) (hU : Measurable U) {M : ℝ}
    (hcap : ∀ x, ‖U x‖ ≤ M) (v : CoeffSpace) :
    ⟪v, coefficientMultiplication U hU hcap v⟫_ℂ =
      (boundedSourceWeakDual cellMeasure U hU hcap
        (waveDensity cellMeasure (cellSynthesis v)) : ℂ) := by
  rw [← cellFourierTransform.symm.inner_map_map v ((coefficientMultiplication U hU hcap) v)]
  change ⟪cellFourierTransform.symm v, cellFourierTransform.symm (cellFourierTransform
    (waveMultiplication U hU hcap (cellFourierTransform.symm v)))⟫_ℂ = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact waveMultiplication_rayleigh U hU hcap _

theorem shifted_sublevels {D : ℕ} {P : Type*} [NormedAddCommGroup P] (G : GridD D → P)
    (hG : ∀ A : ℝ, {m : GridD D | ‖G m‖ ^ 2 ≤ A}.Finite)
    {c : ℝ} (hc : 0 < c) (k : P) (A : ℝ) :
    {m : GridD D | c * ‖G m + k‖ ^ 2 ≤ A}.Finite := by
  let t := Real.sqrt (max 0 (A / c))
  apply (hG ((t + ‖k‖)^2)).subset
  intro m hm
  have hm' : ‖G m + k‖ ^ 2 ≤ max 0 (A / c) :=
    ((le_div_iff₀ hc).2 (by simpa only [mul_comm] using hm)).trans (le_max_right _ _)
  have ht : ‖G m + k‖ ≤ t := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
    simpa only [t, Real.sq_sqrt (le_max_left _ _)] using hm'
  have hsum : ‖G m‖ ≤ t + ‖k‖ := by
    have h := norm_add_le (G m + k) (-k)
    rw [add_neg_cancel_right, norm_neg] at h
    exact h.trans (add_le_add_right ht _)
  exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).2 hsum

/-- The shifted kinetic-plus-potential operator, with its true domain
specified by the existence of a square-integrable right-hand side. -/
theorem exists_selfAdjoint_bloch {P : Type*} [NormedAddCommGroup P]
    (G : Grid → P) (hG : ∀ A : ℝ, {m : Grid | ‖G m‖ ^ 2 ≤ A}.Finite)
    {c : ℝ} (hc : 0 < c) (k : P) (U : Cell → ℝ) (hU : Measurable U)
    {M : ℝ} (hcap : ∀ x, ‖U x‖ ≤ M) :
    ∃ (s : ℝ) (H : CoeffSpace →ₗ.[ℂ] CoeffSpace) (R : CoeffSpace →L[ℂ] CoeffSpace),
      IsSelfAdjoint H ∧ IsCompactOperator R ∧
      (∀ u, ∃ v : H.domain, (v : CoeffSpace) = R u ∧ H v = u) ∧
      (∀ v : H.domain, R (H v) = v) ∧
      ∀ u v, R u = v ↔ ∀ m, ((c * ‖G m + k‖ ^ 2 + s : ℝ) : ℂ) * v m +
        coefficientMultiplication U hU hcap v m = u m := by
  let B := coefficientMultiplication U hU hcap
  let e := fun m => c * ‖G m + k‖ ^ 2
  let s : ℝ := ‖B‖ + 1
  have hs : 1 ≤ s := le_add_of_nonneg_left B.opNorm_nonneg
  have hsB : ‖B‖ < s := by dsimp [s]; linarith
  obtain ⟨R, hRc, hRs, hR⟩ := compact_symmetric_shifted_inverse e
    (fun m => mul_nonneg hc.le (sq_nonneg _)) (shifted_sublevels G hG hc k) B
    (coefficientMultiplication_symmetric U hU hcap) s hs hsB
  have hi : Function.Injective R := by
    intro u u' he
    apply Subtype.ext
    funext m
    exact ((hR u (R u')).1 he m).symm.trans ((hR u' (R u')).1 rfl m)
  let H := inversePMap R hi
  refine ⟨s, H, R, inversePMap_selfAdjoint R hi hRs, hRc, ?_, ?_, hR⟩
  · intro u
    exact ⟨⟨R u, LinearMap.mem_range_self _ u⟩, rfl, inversePMap_right R hi u⟩
  · intro v
    exact inversePMap_left R hi v

end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.exists_selfAdjoint_bloch
