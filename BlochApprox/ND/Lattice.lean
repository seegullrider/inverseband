import BlochApprox.OrderedProfiles
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Reciprocal lattices and the first Brillouin zone in any finite dimension. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

abbrev Mom (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev BasisD (d : ℕ) := Mom d ≃L[ℝ] Mom d

def freq (B : BasisD d) (j : GridD d) : Mom d :=
  B ((WithLp.equiv 2 (Fin d → ℝ)).symm fun i => (j i : ℝ))

@[simp] theorem freq_zero (B : BasisD d) : freq B 0 = 0 := by
  have he : (WithLp.equiv 2 (Fin d → ℝ)).symm (fun _ => (0 : ℝ)) = 0 := rfl
  simp only [freq,Pi.zero_apply,Int.cast_zero,he,map_zero]

theorem freq_finite (B : BasisD d) (A : ℝ) : {j : GridD d | ‖freq B j‖ ^ 2 ≤ A}.Finite := by
  let R := ‖B.symm.toContinuousLinearMap‖ * Real.sqrt A
  refine (Set.Finite.pi' (fun _ : Fin d => finite_Icc ⌈-R⌉ ⌊R⌋)).subset ?_
  intro j hj i
  have hl := PiLp.norm_apply_le (B.symm (freq B j)) i
  have hi : |(j i : ℝ)| ≤ R := by
    have h := B.symm.toContinuousLinearMap.le_opNorm (freq B j)
    have h' : ‖freq B j‖ ≤ Real.sqrt A := Real.le_sqrt_of_sq_le hj
    have u := hl.trans (h.trans (mul_le_mul_of_nonneg_left h' (norm_nonneg _)))
    simpa [freq,Real.norm_eq_abs,R] using u
  exact ⟨Int.ceil_le.mpr (abs_le.mp hi).1,Int.le_floor.mpr (abs_le.mp hi).2⟩

def zone (B : BasisD d) : Set (Mom d) :=
  {k | ∀ m : GridD d, ‖k‖ ≤ ‖k - freq B m‖}

theorem freq_neg (B : BasisD d) (m : GridD d) :
    freq B (-m) = -freq B m := by
  unfold freq
  rw [← map_neg B]
  congr 1
  apply (WithLp.equiv 2 (Fin d → ℝ)).injective
  ext i
  simp

theorem zone_isClosed (B : BasisD d) :
    IsClosed (zone B) := by
  unfold zone
  simp only [setOf_forall]
  exact isClosed_iInter fun m : GridD d =>
    isClosed_le continuous_norm ((continuous_id : Continuous (id : Mom d → Mom d)).sub
      (continuous_const (y := freq B m))).norm

private theorem firstZone_inner_bound (B : BasisD d)
    {k : Mom d} (hk : k ∈ zone B) (m : GridD d) :
    |⟪freq B m, k⟫_ℝ| ≤ ‖freq B m‖ ^ 2 / 2 := by
  have hp := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hk m)
  have hn := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hk (-m))
  rw [freq_neg, sub_neg_eq_add, norm_add_sq_real] at hn
  rw [norm_sub_sq_real] at hp
  rw [real_inner_comm k (freq B m), abs_le]
  constructor <;> linarith

theorem zone_bounded (B : BasisD d) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ k ∈ zone B, ‖k‖ ≤ R := by
  classical
  let e (i : Fin d) : GridD d := Pi.single i 1
  let D := B.symm.toContinuousLinearMap.adjoint
  let A := B.toContinuousLinearMap.adjoint
  let g (i : Fin d) := ‖freq B (e i)‖ ^ 2 / 2
  have hg (i) : 0 ≤ g i := by dsimp [g]; positivity
  let R := ‖D‖ * Real.sqrt (∑ i, g i ^ 2)
  refine ⟨R, mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  intro k hk
  have hcoord (i : Fin d) : |A k i| ≤ g i := by
    have h : ⟪freq B (e i), k⟫_ℝ = A k i := by
      unfold freq
      change ⟪B.toContinuousLinearMap ((WithLp.equiv 2 (Fin d → ℝ)).symm
        fun j => (e i j : ℝ)), k⟫_ℝ = A k i
      rw [← ContinuousLinearMap.adjoint_inner_right B.toContinuousLinearMap]
      simp [PiLp.inner_apply, e, A, Pi.single_apply, Finset.sum_ite_eq']
    rw [← h]
    exact firstZone_inner_bound B hk (e i)
  have hinv : D (A k) = k := by
    change (D.comp A) k = k
    have h : D.comp A = ContinuousLinearMap.id ℝ (Mom d) := by
      dsimp [D, A]
      rw [← ContinuousLinearMap.adjoint_comp, B.coe_comp_coe_symm, ContinuousLinearMap.adjoint_id]
    rw [h]
    rfl
  have hsum : ‖A k‖ ≤ Real.sqrt (∑ i, g i ^ 2) := by
    rw [PiLp.norm_eq_of_L2]
    apply Real.sqrt_le_sqrt
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord i) _
  rw [← hinv]
  exact (D.le_opNorm (A k)).trans (mul_le_mul_of_nonneg_left hsum (norm_nonneg _))

theorem zone_isCompact (B : BasisD d) :
    IsCompact (zone B) := by
  obtain ⟨R, _, hR⟩ := zone_bounded B
  apply Metric.isCompact_of_isClosed_isBounded (zone_isClosed B)
  apply (Metric.isBounded_closedBall : Bornology.IsBounded (Metric.closedBall (0 : Mom d) R)).subset
  intro k hk
  simpa only [Metric.mem_closedBall, dist_zero_right] using hR k hk

theorem freq_lower (B : BasisD d) {m : GridD d}
    (hm : m ≠ 0) : (‖B.symm.toContinuousLinearMap‖ + 1)⁻¹ ≤ ‖freq B m‖ := by
  let u : Mom d := (WithLp.equiv 2 (Fin d → ℝ)).symm fun i => (m i : ℝ)
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! h
    exact hm (funext h)
  have h₁ : (1 : ℝ) ≤ |(m i : ℝ)| := by
    have hi' : (1 : ℤ) ≤ |m i| := by
      rcases lt_or_gt_of_ne hi with h | h
      · rw [abs_of_nonpos h.le]
        omega
      · rw [abs_of_nonneg h.le]
        omega
    exact_mod_cast hi'
  have hu : 1 ≤ ‖u‖ := h₁.trans (by simpa [u, Real.norm_eq_abs] using PiLp.norm_apply_le u i)
  have hh := B.symm.toContinuousLinearMap.le_opNorm (B u)
  change ‖B.symm (B u)‖ ≤ _ at hh
  rw [B.symm_apply_apply] at hh
  rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
  exact hu.trans (hh.trans (by dsimp [freq, u] at *; nlinarith [norm_nonneg (B u)]))

theorem zone_contains_ball (B : BasisD d) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : Mom d) r ⊆ zone B := by
  let r := (‖B.symm.toContinuousLinearMap‖ + 1)⁻¹ / 2
  refine ⟨r, by dsimp [r]; positivity, ?_⟩
  intro k hk m
  by_cases hm : m = 0
  · rw [hm, freq_zero, sub_zero]
  · have hk' : ‖k‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hk
    have h₁ := freq_lower B hm
    have h₂ := norm_sub_norm_le (freq B m) k
    rw [norm_sub_rev] at h₂
    dsimp [r] at hk'
    linarith

/-- Points equidistant from the origin and another reciprocal point have zero volume. -/
theorem reciprocal_ties_null (B : BasisD d) :
    volume {k : Mom d | ∃ m : GridD d, m ≠ 0 ∧ ‖k‖ = ‖k - freq B m‖} = 0 := by
  have hplane (m : GridD d) :
      volume {k : Mom d | m ≠ 0 ∧ ‖k‖ = ‖k - freq B m‖} = 0 := by
    by_cases hm : m = 0
    · simp [hm]
    let g := freq B m
    have hg : g ≠ 0 := by
      intro h
      have hu := freq_lower B hm
      change (‖B.symm.toContinuousLinearMap‖ + 1)⁻¹ ≤ ‖g‖ at hu
      rw [h, norm_zero] at hu
      exact (not_le_of_gt (by positivity)) hu
    let F : Mom d →ₗ[ℝ] ℝ := (innerSL ℝ g).toLinearMap
    have hproper : LinearMap.ker F ≠ ⊤ := by
      intro h
      have hz : g ∈ LinearMap.ker F := by rw [h]; exact Submodule.mem_top
      change ⟪g, g⟫_ℝ = 0 at hz
      rw [real_inner_self_eq_norm_sq] at hz
      exact (pow_ne_zero _ (norm_ne_zero_iff.2 hg)) hz
    have heq : {k : Mom d | m ≠ 0 ∧ ‖k‖ = ‖k - freq B m‖} =
        (fun k : Mom d => k + (-1 / 2 : ℝ) • g) ⁻¹' (LinearMap.ker F : Set (Mom d)) := by
      ext k
      change m ≠ 0 ∧ ‖k‖ = ‖k - g‖ ↔ ⟪g, k + (-1 / 2 : ℝ) • g⟫_ℝ = 0
      have he : ‖k‖ = ‖k - g‖ ↔ ‖k‖ ^ 2 = ‖k - g‖ ^ 2 := by
        constructor
        · intro h
          rw [h]
        · intro h
          apply le_antisymm
          · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h.le
          · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h.ge
      rw [he, norm_sub_sq_real, real_inner_comm g k, inner_add_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
      constructor
      · rintro ⟨_, h⟩
        linarith
      · intro h
        exact ⟨hm, by linarith⟩
    rw [heq, measure_preimage_add_right]
    exact Measure.addHaar_submodule volume (LinearMap.ker F) hproper
  simp only [setOf_exists]
  exact measure_iUnion_null hplane


theorem freq_ne (B : BasisD d) {j : GridD d} (h : j ≠ 0) : freq B j ≠ 0 := by
  intro he
  have hl := freq_lower B h
  rw [he,norm_zero] at hl
  exact (not_le_of_gt (by positivity)) hl

theorem zone_pos (B : BasisD d) : 0 < volume (zone B) := by
  obtain ⟨r,hr,hs⟩ := zone_contains_ball B
  exact (Metric.measure_ball_pos volume 0 hr).trans_le (measure_mono hs)

end BlochApprox.ND
