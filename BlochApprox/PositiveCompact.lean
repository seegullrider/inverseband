import BlochApprox.BlochOperator
import Mathlib.LinearAlgebra.SesquilinearForm
import Mathlib.Topology.Order.IsLUB

/-! The top Rayleigh value of a positive compact operator is an eigenvalue. -/

open Set Filter
open scoped InnerProductSpace Topology

noncomputable section

namespace BlochApprox.Harmonics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

attribute [local instance] InnerProductSpace.rclikeToReal

def symmetricRealForm (A : E →L[ℂ] E) : LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (fun x y => ⟪x, A y⟫_ℝ)
    (fun x y z => inner_add_left x y (A z))
    (fun r x y => inner_smul_left_eq_smul x (A y) r)
    (fun x y z => by dsimp only; rw [map_add, inner_add_right])
    (fun r x y => by
      have h : A (r • y) = r • A y := (A.restrictScalars ℝ).map_smul r y
      dsimp only
      rw [h, inner_smul_right_eq_smul])

theorem symmetricRealForm_apply (A : E →L[ℂ] E) (x y : E) :
    symmetricRealForm A x y = (⟪x, A y⟫_ℂ).re := rfl

private theorem symmetricRealForm_symm (A : E →L[ℂ] E) (ha : A.toLinearMap.IsSymmetric) :
    (symmetricRealForm A).IsSymm := by
  intro x y
  simp only [symmetricRealForm_apply, RingHom.id_apply]
  calc
    (⟪x, A y⟫_ℂ).re = (⟪A x, y⟫_ℂ).re := congrArg Complex.re (ha x y).symm
    _ = (⟪y, A x⟫_ℂ).re := by rw [← inner_conj_symm y (A x), Complex.conj_re]

theorem reInner_op_le (A : E →L[ℂ] E) (x : E) :
    (⟪x, A x⟫_ℂ).re ≤ ‖A‖ * ‖x‖ ^ 2 := by
  calc
    _ ≤ ‖⟪x, A x⟫_ℂ‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
    _ ≤ ‖x‖ * ‖A x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg _)
    _ = _ := by ring

theorem positive_residual_bound (A : E →L[ℂ] E) (ha : A.toLinearMap.IsSymmetric)
    (hp : ∀ x, 0 ≤ (⟪x, A x⟫_ℂ).re) (x : E) :
    ‖A x‖ ^ 2 ≤ ‖A‖ * (⟪x, A x⟫_ℂ).re := by
  let F := symmetricRealForm A
  have h := F.apply_sq_le_of_symm (fun z => hp z) (symmetricRealForm_symm A ha) x (A x)
  have hdiag : F x (A x) = ‖A x‖ ^ 2 := by
    rw [symmetricRealForm_apply, ← show ⟪A x, A x⟫_ℂ = ⟪x, A (A x)⟫_ℂ from ha x (A x)]
    exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (A x)).symm
  rw [hdiag] at h
  have hu := mul_le_mul_of_nonneg_left (reInner_op_le A (A x)) (hp x)
  change (‖A x‖ ^ 2) ^ 2 ≤ (⟪x, A x⟫_ℂ).re * (⟪A x, A (A x)⟫_ℂ).re at h
  by_cases hz : ‖A x‖ ^ 2 = 0
  · rw [hz]
    exact mul_nonneg A.opNorm_nonneg (hp x)
  · have hpos : 0 < ‖A x‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hz)
    apply (mul_le_mul_right hpos).1
    calc
      _ = (‖A x‖ ^ 2) ^ 2 := by ring
      _ ≤ (⟪x, A x⟫_ℂ).re * (⟪A x, A (A x)⟫_ℂ).re := h
      _ ≤ _ := hu.trans_eq (by ring)

private theorem exists_unit_vector [Nontrivial E] : ∃ x : E, ‖x‖ = 1 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  refine ⟨((‖u‖⁻¹ : ℝ) : ℂ) • u, ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]

theorem reInner_le_of_unit (A : E →L[ℂ] E) (a : ℝ)
    (ha : ∀ x, ‖x‖ = 1 → (⟪x, A x⟫_ℂ).re ≤ a) (x : E) :
    (⟪x, A x⟫_ℂ).re ≤ a * ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  let z := ((‖x‖⁻¹ : ℝ) : ℂ) • x
  have hz : ‖z‖ = 1 := by
    change ‖(‖x‖⁻¹ : ℝ) • x‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
  have hxz : x = (‖x‖ : ℂ) • z := by
    change x = ‖x‖ • (‖x‖⁻¹ • x)
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hq : (⟪x, A x⟫_ℂ).re = ‖x‖ ^ 2 * (⟪z, A z⟫_ℂ).re := by
    conv_lhs => rw [hxz]
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [hq, mul_comm a]
  exact mul_le_mul_of_nonneg_left (ha z hz) (sq_nonneg _)

theorem compact_top_eigen [Nontrivial E] (A : E →L[ℂ] E)
    (hc : IsCompactOperator A) (hs : A.toLinearMap.IsSymmetric)
    (hp : ∀ x, x ≠ 0 → 0 < (⟪x, A x⟫_ℂ).re) :
    ∃ (a : ℝ) (v : E), 0 < a ∧ ‖v‖ = 1 ∧ A v = (a : ℂ) • v ∧
      ∀ x, (⟪x, A x⟫_ℂ).re ≤ a * ‖x‖ ^ 2 := by
  let f := fun x : E => (⟪x, A x⟫_ℂ).re
  let T := f '' {x : E | ‖x‖ = 1}
  let a := sSup T
  obtain ⟨u, hu⟩ := exists_unit_vector (E := E)
  have huT : f u ∈ T := mem_image_of_mem _ hu
  have hb : BddAbove T := by
    refine ⟨‖A‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    change ‖x‖ = 1 at hx
    simpa only [hx, one_pow, mul_one] using reInner_op_le A x
  have ha : 0 < a := (hp u (by rw [← norm_ne_zero_iff, hu]; norm_num)).trans_le (le_csSup hb huT)
  have hupper : ∀ x, f x ≤ a * ‖x‖ ^ 2 :=
    reInner_le_of_unit A a (fun x hx => le_csSup hb (mem_image_of_mem _ hx))
  obtain ⟨q, _, hq, hqmem⟩ := exists_seq_tendsto_sSup (⟨f u, huT⟩ : T.Nonempty) hb
  choose x hx hxq using hqmem
  change ∀ n, ‖x n‖ = 1 at hx
  let S : E →L[ℂ] E := (a : ℂ) • ContinuousLinearMap.id ℂ E - A
  have hS (z : E) : (⟪z, S z⟫_ℂ).re = a * ‖z‖ ^ 2 - f z := by
    change (⟪z, (a : ℂ) • z - A z⟫_ℂ).re = _
    rw [inner_sub_right, Complex.sub_re, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    change a * (⟪z, z⟫_ℂ).re - f z = _
    have hz : (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 :=
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) z).symm
    rw [hz]
  have hs' : S.toLinearMap.IsSymmetric := by
    intro z w
    change ⟪(a : ℂ) • z - A z, w⟫_ℂ = ⟪z, (a : ℂ) • w - A w⟫_ℂ
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      show ⟪A z, w⟫_ℂ = ⟪z, A w⟫_ℂ from hs z w]
  have hz (n : ℕ) : ‖S (x n)‖ ^ 2 ≤ ‖S‖ * (a - q n) := by
    have h := positive_residual_bound S hs' (fun z => by rw [hS]; exact sub_nonneg.2 (hupper z)) (x n)
    simpa only [hS, hx, one_pow, mul_one, hxq] using h
  have hzt : Tendsto (fun n => ‖S (x n)‖ ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => sq_nonneg _) hz
    change Tendsto q atTop (𝓝 a) at hq
    simpa only [sub_self, mul_zero] using
      (tendsto_const_nhds (x := ‖S‖)).mul ((tendsto_const_nhds (x := a)).sub hq)
  have ht : Tendsto (fun n => S (x n)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have h := (Real.continuous_sqrt.tendsto _).comp hzt
    have hEq (n : ℕ) : Real.sqrt (‖S (x n)‖ ^ 2) = ‖S (x n)‖ := Real.sqrt_sq (norm_nonneg _)
    simpa only [Function.comp_def, sub_zero, hEq, Real.sqrt_zero] using h
  obtain ⟨C, hC, hAC⟩ := hc.image_closedBall_subset_compact 1
  have hxC (n : ℕ) : A (x n) ∈ C := hAC (mem_image_of_mem _
    (by simp [Metric.mem_closedBall, dist_zero_right, hx]))
  obtain ⟨y, _, φ, hφ, hφt⟩ := hC.tendsto_subseq hxC
  let v := ((a : ℂ)⁻¹) • y
  have hxt : Tendsto (x ∘ φ) atTop (𝓝 v) := by
    have hv := (tendsto_const_nhds (x := (a : ℂ)⁻¹)).smul ((ht.comp hφ.tendsto_atTop).add hφt)
    rw [show (0 : E) + y = y by simp] at hv
    convert hv using 1
    funext n
    change x (φ n) = (a : ℂ)⁻¹ • ((a : ℂ) • x (φ n) - A (x (φ n)) + A (x (φ n)))
    rw [sub_add_cancel, smul_smul, inv_mul_cancel₀ (by exact_mod_cast ha.ne'), one_smul]
  have hvn : ‖v‖ = 1 := tendsto_nhds_unique hxt.norm
    (by simpa only [Function.comp_apply, hx] using tendsto_const_nhds)
  have hvS : S v = 0 := tendsto_nhds_unique (S.continuous.continuousAt.tendsto.comp hxt)
    (ht.comp hφ.tendsto_atTop)
  refine ⟨a, v, ha, hvn, ?_, hupper⟩
  exact (sub_eq_zero.1 hvS).symm

end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.compact_top_eigen
