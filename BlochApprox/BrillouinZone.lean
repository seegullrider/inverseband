import BlochApprox.OrderedProfiles
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The closed first Brillouin zone with normalized planar Lebesgue measure. -/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section

namespace BlochApprox.Harmonics

def firstBrillouinZone (B : Momentum ≃L[ℝ] Momentum) : Set Momentum :=
  {k | ∀ m : Grid, ‖k‖ ≤ ‖k - reciprocalVector B m‖}

private theorem reciprocalVector_neg (B : Momentum ≃L[ℝ] Momentum) (m : Grid) :
    reciprocalVector B (-m) = -reciprocalVector B m := by
  unfold reciprocalVector
  rw [← map_neg B]
  congr 1
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  ext i
  simp

theorem firstBrillouinZone_isClosed (B : Momentum ≃L[ℝ] Momentum) :
    IsClosed (firstBrillouinZone B) := by
  unfold firstBrillouinZone
  simp only [setOf_forall]
  exact isClosed_iInter fun m : Grid =>
    isClosed_le continuous_norm ((continuous_id : Continuous (id : Momentum → Momentum)).sub
      (continuous_const (y := reciprocalVector B m))).norm

private theorem firstZone_inner_bound (B : Momentum ≃L[ℝ] Momentum)
    {k : Momentum} (hk : k ∈ firstBrillouinZone B) (m : Grid) :
    |⟪reciprocalVector B m, k⟫_ℝ| ≤ ‖reciprocalVector B m‖ ^ 2 / 2 := by
  have hp := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hk m)
  have hn := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hk (-m))
  rw [reciprocalVector_neg, sub_neg_eq_add, norm_add_sq_real] at hn
  rw [norm_sub_sq_real] at hp
  rw [real_inner_comm k (reciprocalVector B m), abs_le]
  constructor <;> linarith

theorem firstBrillouinZone_bounded (B : Momentum ≃L[ℝ] Momentum) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ k ∈ firstBrillouinZone B, ‖k‖ ≤ R := by
  classical
  let e (i : Fin 2) : Grid := Pi.single i 1
  let D := B.symm.toContinuousLinearMap.adjoint
  let A := B.toContinuousLinearMap.adjoint
  let g (i : Fin 2) := ‖reciprocalVector B (e i)‖ ^ 2 / 2
  have hg (i) : 0 ≤ g i := by dsimp [g]; positivity
  let R := ‖D‖ * (g 0 + g 1)
  refine ⟨R, mul_nonneg (norm_nonneg _) (add_nonneg (hg _) (hg _)), ?_⟩
  intro k hk
  have hcoord (i : Fin 2) : |A k i| ≤ g i := by
    have h : ⟪reciprocalVector B (e i), k⟫_ℝ = A k i := by
      unfold reciprocalVector
      change ⟪B.toContinuousLinearMap ((WithLp.equiv 2 (Fin 2 → ℝ)).symm
        fun j => (e i j : ℝ)), k⟫_ℝ = A k i
      rw [← ContinuousLinearMap.adjoint_inner_right B.toContinuousLinearMap]
      simp [PiLp.inner_apply, e, A, Pi.single_apply, Finset.sum_ite_eq']
    rw [← h]
    exact firstZone_inner_bound B hk (e i)
  have hinv : D (A k) = k := by
    change (D.comp A) k = k
    have h : D.comp A = ContinuousLinearMap.id ℝ Momentum := by
      dsimp [D, A]
      rw [← ContinuousLinearMap.adjoint_comp, B.coe_comp_coe_symm, ContinuousLinearMap.adjoint_id]
    rw [h]
    rfl
  have hsum : ‖A k‖ ≤ |A k 0| + |A k 1| := by
    apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))).1
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    nlinarith [mul_nonneg (abs_nonneg (A k 0)) (abs_nonneg (A k 1))]
  rw [← hinv]
  exact (D.le_opNorm (A k)).trans
    (mul_le_mul_of_nonneg_left (hsum.trans (add_le_add (hcoord 0) (hcoord 1))) (norm_nonneg _))

theorem firstBrillouinZone_isCompact (B : Momentum ≃L[ℝ] Momentum) :
    IsCompact (firstBrillouinZone B) := by
  obtain ⟨R, _, hR⟩ := firstBrillouinZone_bounded B
  apply Metric.isCompact_of_isClosed_isBounded (firstBrillouinZone_isClosed B)
  apply (Metric.isBounded_closedBall : Bornology.IsBounded (Metric.closedBall (0 : Momentum) R)).subset
  intro k hk
  simpa only [Metric.mem_closedBall, dist_zero_right] using hR k hk

private theorem reciprocalVector_lower (B : Momentum ≃L[ℝ] Momentum) {m : Grid}
    (hm : m ≠ 0) : (‖B.symm.toContinuousLinearMap‖ + 1)⁻¹ ≤ ‖reciprocalVector B m‖ := by
  let u : Momentum := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i => (m i : ℝ)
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
  exact hu.trans (hh.trans (by dsimp [reciprocalVector, u] at *; nlinarith [norm_nonneg (B u)]))

theorem firstBrillouinZone_contains_ball (B : Momentum ≃L[ℝ] Momentum) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : Momentum) r ⊆ firstBrillouinZone B := by
  let r := (‖B.symm.toContinuousLinearMap‖ + 1)⁻¹ / 2
  refine ⟨r, by dsimp [r]; positivity, ?_⟩
  intro k hk m
  by_cases hm : m = 0
  · have hz : reciprocalVector B (0 : Grid) = 0 := by
      have he : (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun _ => (0 : ℝ)) = 0 := by
        apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
        rfl
      simp only [reciprocalVector, Pi.zero_apply, Int.cast_zero, he, map_zero]
    rw [hm, hz, sub_zero]
  · have hk' : ‖k‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hk
    have h₁ := reciprocalVector_lower B hm
    have h₂ := norm_sub_norm_le (reciprocalVector B m) k
    rw [norm_sub_rev] at h₂
    dsimp [r] at hk'
    linarith

abbrev BrillouinZone (B : Momentum ≃L[ℝ] Momentum) := ↥(firstBrillouinZone B)

instance (B : Momentum ≃L[ℝ] Momentum) : CompactSpace (BrillouinZone B) :=
  isCompact_iff_compactSpace.1 (firstBrillouinZone_isCompact B)

def brillouinMeasure (B : Momentum ≃L[ℝ] Momentum) : Measure (BrillouinZone B) :=
  (volume (firstBrillouinZone B))⁻¹ • (volume.comap Subtype.val)

theorem brillouinMeasure_probability (B : Momentum ≃L[ℝ] Momentum) :
    IsProbabilityMeasure (brillouinMeasure B) := by
  let K := firstBrillouinZone B
  have hm : MeasurableEmbedding (Subtype.val : K → Momentum) :=
    MeasurableEmbedding.subtype_coe (firstBrillouinZone_isClosed B).measurableSet
  have ht : volume K ≠ ∞ := (firstBrillouinZone_isCompact B).measure_lt_top.ne
  obtain ⟨r, hr, hball⟩ := firstBrillouinZone_contains_ball B
  have hp : volume K ≠ 0 := ((Metric.measure_ball_pos volume 0 hr).trans_le
    (measure_mono hball)).ne'
  constructor
  change ((volume K)⁻¹ • (volume.comap (Subtype.val : K → Momentum))) Set.univ = 1
  rw [Measure.smul_apply, smul_eq_mul, hm.comap_apply, image_univ, Subtype.range_coe,
    ENNReal.inv_mul_cancel hp ht]

/-- Points equidistant from the origin and another reciprocal point have zero planar area. -/
theorem reciprocal_ties_null (B : Momentum ≃L[ℝ] Momentum) :
    volume {k : Momentum | ∃ m : Grid, m ≠ 0 ∧ ‖k‖ = ‖k - reciprocalVector B m‖} = 0 := by
  have hplane (m : Grid) :
      volume {k : Momentum | m ≠ 0 ∧ ‖k‖ = ‖k - reciprocalVector B m‖} = 0 := by
    by_cases hm : m = 0
    · simp [hm]
    let g := reciprocalVector B m
    have hg : g ≠ 0 := by
      intro h
      have hu := reciprocalVector_lower B hm
      change (‖B.symm.toContinuousLinearMap‖ + 1)⁻¹ ≤ ‖g‖ at hu
      rw [h, norm_zero] at hu
      exact (not_le_of_gt (by positivity)) hu
    let F : Momentum →ₗ[ℝ] ℝ := (innerSL ℝ g).toLinearMap
    have hproper : LinearMap.ker F ≠ ⊤ := by
      intro h
      have hz : g ∈ LinearMap.ker F := by rw [h]; exact Submodule.mem_top
      change ⟪g, g⟫_ℝ = 0 at hz
      rw [real_inner_self_eq_norm_sq] at hz
      exact (pow_ne_zero _ (norm_ne_zero_iff.2 hg)) hz
    have heq : {k : Momentum | m ≠ 0 ∧ ‖k‖ = ‖k - reciprocalVector B m‖} =
        (fun k : Momentum => k + (-1 / 2 : ℝ) • g) ⁻¹' (LinearMap.ker F : Set Momentum) := by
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

local instance instBrillouinZoneLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

def rawZoneLoss (B : Momentum ≃L[ℝ] Momentum) (c : ℝ) {N : ℕ}
    (target : Fin N → Lp ℝ 2 (brillouinMeasure B)) (V : CellSource) : ℝ :=
  ∑ i : Fin N, ∫ q : BrillouinZone B, (spectralBlochBand (reciprocalVector B) c q.val V i -
    target i q) ^ 2 ∂(volume.comap Subtype.val)

theorem spectralRms_eq_rawZoneLoss (B : Momentum ≃L[ℝ] Momentum) (c : ℝ) {N : ℕ}
    (target : Fin N → Lp ℝ 2 (brillouinMeasure B)) (V : CellSource) :
    spectralBandRms (brillouinMeasure B) (reciprocalVector B) c
      (Subtype.val : BrillouinZone B → Momentum) target V =
      Real.sqrt (rawZoneLoss B c target V / ((N : ℝ) * (volume (firstBrillouinZone B)).toReal)) := by
  let A := (volume (firstBrillouinZone B)).toReal
  have hJ : 0 ≤ rawZoneLoss B c target V :=
    Finset.sum_nonneg fun _ _ => integral_nonneg (fun _ => sq_nonneg _)
  have he : spectralBandLoss (brillouinMeasure B) (reciprocalVector B) c
      (Subtype.val : BrillouinZone B → Momentum) target V = rawZoneLoss B c target V / A := by
    unfold spectralBandLoss brillouinMeasure rawZoneLoss
    simp_rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    rw [← Finset.mul_sum, div_eq_mul_inv]
    exact mul_comm _ _
  rw [spectralBandRms, he, Real.sqrt_div hJ, Real.sqrt_div hJ,
    Real.sqrt_mul (Nat.cast_nonneg _ : (0 : ℝ) ≤ N)]
  rw [div_div, mul_comm (Real.sqrt A)]

end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.firstBrillouinZone_isCompact
#print axioms BlochApprox.Harmonics.brillouinMeasure_probability
#print axioms BlochApprox.Harmonics.reciprocal_ties_null
#print axioms BlochApprox.Harmonics.spectralRms_eq_rawZoneLoss
