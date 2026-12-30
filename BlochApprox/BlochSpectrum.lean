import BlochApprox.BlochFormResolvent
import BlochApprox.OrderedForm

/-! The ordered Bloch eigenvalues on the entire plane-wave space. -/

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

namespace BlochApprox.Harmonics

local instance instBlochSpectrumLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {dim : ℕ}

private theorem coefficientSpace_infiniteDimensional [NeZero dim] : ¬ FiniteDimensional ℂ (Modes dim) := by
  classical
  let m (n : ℕ) : GridD dim := fun _ => (n : ℤ)
  have hm : Function.Injective m := by
    intro a b h
    have hk := congrFun h (0 : Fin dim)
    change (a : ℤ) = (b : ℤ) at hk
    exact_mod_cast hk
  let e (n : ℕ) : Modes dim := lp.single 2 (m n) 1
  have ho : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪(lp.single 2 (m i) 1 : Modes dim), (lp.single 2 (m j) 1 : Modes dim)⟫_ℂ = _
    rw [lp.inner_single_left]
    by_cases h : i = j
    · subst j
      simp [lp.single_apply_self]
    · rw [lp.single_apply_ne (E := fun _ : GridD dim => ℂ) 2 (m j) 1 (fun he => h (hm he))]
      simp [h]
  intro hfin
  letI := hfin
  exact Module.Finite.not_linearIndependent_of_infinite e ho.linearIndependent

variable {P : Type*} [NormedAddCommGroup P]

private theorem unit_kinetic_norm_le (G : GridD dim → P) (k : P) {n : ℕ} (T : FormSpaces
    (kineticFormDomain G) n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : FormUnit (kineticFormDomain G) T,
      ‖shiftedKineticVector G k (v.val : kineticFormDomain G)‖ ≤ C := by
  haveI : FiniteDimensional ℂ T.val := FiniteDimensional.of_finrank_pos (by
    rw [T.property]
    omega)
  let A := ((shiftedKineticLinear G k).comp T.val.subtype).toContinuousLinearMap
  refine ⟨‖A‖, A.opNorm_nonneg, fun v => ?_⟩
  have h := A.le_opNorm v.val
  rw [v.property, mul_one] at h
  exact h

private theorem shiftedForm_bddAbove (G : GridD dim → P) (k : P) {c s : ℝ} (hc : 0 ≤ c)
    (B : Modes dim →L[ℂ] Modes dim) {n : ℕ} (T : FormSpaces (kineticFormDomain G) n) :
    BddAbove (range fun v : FormUnit (kineticFormDomain G) T =>
      shiftedBlochForm G k c s B (v.val : kineticFormDomain G) (v.val : kineticFormDomain G) - s) := by
  obtain ⟨C, hC, hb⟩ := unit_kinetic_norm_le G k T
  refine ⟨c * C ^ 2 + ‖B‖, ?_⟩
  rintro _ ⟨v, rfl⟩
  let w : kineticFormDomain G := v.val
  have hn : ‖(w : Modes dim)‖ = 1 := v.property
  have h₁ := mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hC).2 (hb v)) hc
  have h₂ := reInner_op_le B (w : Modes dim)
  rw [hn, one_pow, mul_one] at h₂
  change shiftedBlochForm G k c s B w w - s ≤ _
  rw [shiftedBlochForm_diagonal, kineticForm, hn, one_pow, mul_one, add_sub_cancel_right]
  exact add_le_add h₁ h₂

section Frame
variable {X : Type*} [MeasurableSpace X] (ν : Measure X)
  (synth : Modes dim →ₗᵢ[ℝ] Lp ℂ 2 ν)
  (V : WeakDual ℝ (Lp ℝ 1 ν)) (B : Modes dim →L[ℂ] Modes dim)
  (hpair : ∀ v, (⟪v, B v⟫_ℂ).re = V (waveDensity ν (synth v)))

include hpair in
private theorem formMinmax_eq_fullBand (G : GridD dim → P) (k : P) (c s : ℝ)
    (n : ℕ) :
    formMinmax (kineticFormDomain G)
      (shiftedBlochForm G k c s B) s n =
    frameBand ν synth G c k V n := by
  unfold formMinmax frameBand
  apply congrArg sInf
  apply congrArg (fun f : FormSpaces (kineticFormDomain G) n → ℝ => range f)
  funext T
  apply congrArg sSup
  apply congrArg (fun f : FormUnit (kineticFormDomain G) T → ℝ => range f)
  funext v
  let w : kineticFormDomain G := v.val
  have hn : ‖(w : Modes dim)‖ = 1 := v.property
  change shiftedBlochForm G k c s B w w - s =
    kineticForm G c k w + V (waveDensity ν (synth (w : Modes dim)))
  rw [shiftedBlochForm_diagonal, hpair,
    hn, one_pow, mul_one, add_sub_cancel_right]

include hpair in
/-- The cutoff-free form gives every ordered eigenvalue of the actual
self-adjoint Bloch operator. The threshold equivalence specifies multiplicity
by the number of orthogonal eigenvectors at or below each test energy. -/
theorem exists_frame_operator_ordered_eq [NeZero dim] (G : GridD dim → P)
    (hG : ∀ A : ℝ, {m : GridD dim | ‖G m‖ ^ 2 ≤ A}.Finite)
    {c : ℝ} (hc : 0 < c) (k : P) (hB : B.toLinearMap.IsSymmetric) :
    ∃ (s : ℝ) (H : Modes dim →ₗ.[ℂ] Modes dim) (R : Modes dim →L[ℂ] Modes dim),
      IsSelfAdjoint H ∧ IsCompactOperator R ∧
      (∀ u, ∃ v : H.domain, (v : Modes dim) = R u ∧ H v = u) ∧
      (∀ v : H.domain, R (H v) = v) ∧
      (∀ u v, R u = v ↔ ∀ m, ((c * ‖G m + k‖ ^ 2 + s : ℝ) : ℂ) * v m +
        B v m = u m) ∧
      (∀ n, orderedOperatorBand H s n =
        frameBand ν synth G c k V n) ∧
      ∀ n t, eigenCountLE H s n t ↔
        frameBand ν synth G c k V n ≤ t := by
  let s : ℝ := ‖B‖ + 1
  have hs : 1 ≤ s := le_add_of_nonneg_left B.opNorm_nonneg
  have hsB : ‖B‖ < s := by dsimp [s]; linarith
  let e := fun m => c * ‖G m + k‖ ^ 2
  obtain ⟨R, hRc, hRs, hR⟩ := compact_symmetric_shifted_inverse e
    (fun m => mul_nonneg hc.le (sq_nonneg _)) (shifted_sublevels G hG hc k) B
      hB s hs hsB
  have hi : Function.Injective R := by
    intro u u' he
    apply Subtype.ext
    funext m
    exact ((hR u (R u')).1 he m).symm.trans ((hR u' (R u')).1 rfl m)
  let D := kineticFormDomain G
  let F := shiftedBlochForm G k c s B
  have hmem (z : Modes dim) : R z ∈ D := by
    apply in_formDomain_of_resolvent_rows G k hc (by linarith : 0 ≤ s) (R z) (z - B (R z))
    intro m
    have h := (hR z (R z)).1 rfl m
    change ((e m + s : ℝ) : ℂ) * R z m = z m - B (R z) m
    exact eq_sub_of_add_eq h
  let J := R.toLinearMap.codRestrict D hmem
  have hJ (z : Modes dim) : (J z : Modes dim) = R z := rfl
  have hRep (v : D) (z : Modes dim) : F v (J z) = (⟪(v : Modes dim), z⟫_ℂ).re :=
    shiftedBlochForm_of_rows G k c s B v (J z) z ((hR z (R z)).1 rfl)
  have hF (v : D) : ‖(v : Modes dim)‖ ^ 2 ≤ F v v :=
    shiftedBlochForm_coercive G k hc.le B le_rfl v
  have hp (z : Modes dim) (hz : z ≠ 0) : 0 < (⟪z, R z⟫_ℂ).re := by
    rw [reInner_flip z (R z), ← hJ, ← hRep]
    have hr : (J z : Modes dim) ≠ 0 := by
      rw [hJ, ← map_zero R]
      exact fun h => hz (hi h)
    exact (pow_pos (norm_pos_iff.2 hr) 2).trans_le (hF (J z))
  let H := inversePMap R hi
  have hordered (n : ℕ) : ∃ a : ℝ,
      orderedOperatorBand H s n = a ∧
      frameBand ν synth G c k V n = a ∧
      ∀ t, eigenCountLE H s n t ↔ a ≤ t := by
    obtain ⟨p⟩ := exists_compact_eigenPrefix (coefficientSpace_infiniteDimensional (dim := dim)) R hRc hRs hp (n + 1)
    refine ⟨(p.value (Fin.last n))⁻¹ - s, orderedOperatorBand_inverse hi hp p s, ?_,
      countLE_inverse_iff hi hp p s⟩
    rw [← formMinmax_eq_fullBand ν synth V B hpair G k c s]
    exact formMinmax_eq_prefix D F (shiftedBlochForm_symm G k c s B
      hB)
      (fun v => (sq_nonneg _).trans (hF v)) R J hJ hRep s n p
      (shiftedForm_bddAbove G k hc.le B)
  refine ⟨s, H, R, inversePMap_selfAdjoint R hi hRs, hRc, ?_, inversePMap_left R hi, hR, ?_, ?_⟩
  · intro u
    exact ⟨⟨R u, LinearMap.mem_range_self _ u⟩, rfl, inversePMap_right R hi u⟩
  · intro n
    obtain ⟨a, h₁, h₂, _⟩ := hordered n
    exact h₁.trans h₂.symm
  · intro n t
    obtain ⟨a, _, h₂, h₃⟩ := hordered n
    rw [h₂]
    exact h₃ t

end Frame

theorem exists_bloch_operator_ordered_eq (G : Grid → P)
    (hG : ∀ A : ℝ, {m : Grid | ‖G m‖ ^ 2 ≤ A}.Finite)
    {c : ℝ} (hc : 0 < c) (k : P) (U : Cell → ℝ) (hU : Measurable U)
    {M : ℝ} (hcap : ∀ x, ‖U x‖ ≤ M) :
    ∃ (s : ℝ) (H : CoeffSpace →ₗ.[ℂ] CoeffSpace) (R : CoeffSpace →L[ℂ] CoeffSpace),
      IsSelfAdjoint H ∧ IsCompactOperator R ∧
      (∀ u, ∃ v : H.domain, (v : CoeffSpace) = R u ∧ H v = u) ∧
      (∀ v : H.domain, R (H v) = v) ∧
      (∀ u v, R u = v ↔ ∀ m, ((c * ‖G m + k‖ ^ 2 + s : ℝ) : ℂ) * v m +
        coefficientMultiplication U hU hcap v m = u m) ∧
      (∀ n, orderedOperatorBand H s n =
        fullBlochBand G c k (boundedSourceWeakDual cellMeasure U hU hcap) n) ∧
      ∀ n t, eigenCountLE H s n t ↔
        fullBlochBand G c k (boundedSourceWeakDual cellMeasure U hU hcap) n ≤ t := by
  exact exists_frame_operator_ordered_eq cellMeasure cellSynthesis
    (boundedSourceWeakDual cellMeasure U hU hcap) (coefficientMultiplication U hU hcap)
    (fun v => by rw [coefficientMultiplication_rayleigh, Complex.ofReal_re]) G hG hc k
    (coefficientMultiplication_symmetric U hU hcap)

end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.exists_bloch_operator_ordered_eq
