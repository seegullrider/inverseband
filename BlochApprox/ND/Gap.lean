import BlochApprox.ND.Bands
import BlochApprox.ND.Overlap

/-! Free ground gaps on compact patches and a three-point resolvent weight. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

variable (B : BasisD d)

def gap (c : ℝ) (k : Mom d) (j : GridD d) :=
  kinetic B c k j - c * ‖k‖^2

def Separated (c : ℝ) (k : Mom d) (δ : ℝ) :=
  ∀ j, j ≠ 0 → δ ≤ gap B c k j

theorem gap_eq (c : ℝ) (k : Mom d) (j : GridD d) :
    gap B c k j = c * (‖freq B j‖^2 + 2 * ⟪freq B j,k⟫_ℝ) := by
  rw [gap,kinetic,norm_add_sq_real]
  ring

theorem gap_continuous (c : ℝ) (j : GridD d) : Continuous (fun k => gap B c k j) := by
  unfold gap kinetic
  fun_prop

theorem uniform_gap (hc : 0 < c) {F : Set (Mom d)} (hF : IsCompact F)
    (h : ∀ k ∈ F, ∀ j : GridD d, j ≠ 0 → ‖k‖ < ‖freq B j + k‖) :
    ∃ δ > 0, ∀ k ∈ F, Separated B c k δ := by
  obtain ⟨R,hr⟩ := hF.exists_bound_of_continuousOn continuousOn_id
  let S := {j | ‖freq B j‖^2 ≤ (2*R+1)^2}
  have near : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ j ∈ S, j ≠ 0 → ∀ k ∈ F, δ < gap B c k j := by
    apply (freq_finite B _).eventually_all.mpr
    intro j _
    by_cases hj : j = 0
    · simp [hj]
    simp only [hj,ne_eq,not_false_eq_true,true_implies]
    apply hF.eventually_forall_of_forall_eventually
    intro k hk
    have hp := mul_lt_mul_of_pos_left (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)
      |>.mpr (h _ hk j hj)) hc
    exact (continuous_fst.continuousAt.eventually_lt
      ((gap_continuous B c j).comp continuous_snd).continuousAt (sub_pos.mpr hp))
  obtain ⟨δ,hδ,hδ'⟩ := ((near.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT hc))).exists
  refine ⟨δ,hδ'.1,fun k hk j hj => ?_⟩
  by_cases hmem : j ∈ S
  · exact (hδ j hmem hj k hk).le
  have hfar : 2*R+1 < ‖freq B j‖ := by
    by_contra! hle
    exact hmem (pow_le_pow_left₀ (norm_nonneg _) hle 2)
  have hd := norm_sub_norm_le (freq B j) (-k)
  rw [norm_neg, sub_neg_eq_add] at hd
  have hx : ‖k‖+1 ≤ ‖freq B j+k‖ := by
    have hk' : ‖k‖ ≤ R := hr k hk
    linarith
  have hl := pow_le_pow_left₀ (show 0 ≤ ‖k‖+1 by positivity) hx 2
  unfold gap kinetic
  apply hδ'.2.le.trans
  nlinarith only [mul_le_mul_of_nonneg_left hl hc.le,mul_nonneg hc.le (norm_nonneg k)]

theorem inverse_midpoint {u v w : ℝ} (hu : 0 < u) (hw : 0 < w)
    (he : u+w = 2*v) (hne : u ≠ w) :
    2*v⁻¹ < u⁻¹ + w⁻¹ := by
  have hv : 0 < v := by linarith
  rw [show v = (u+w)/2 by linarith]
  field_simp
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]

theorem reciprocal_strict (hc : 0 < c) {k a : Mom d} {δ : ℝ} (hd : 0 < δ)
    (h₁ : Separated B c (k+a) δ) (h₂ : Separated B c (k+ -a) δ)
    {j : GridD d} (hj : j ≠ 0) (ha : ⟪freq B j,a⟫_ℝ ≠ 0) :
    2 * (gap B c k j)⁻¹ < (gap B c (k+a) j)⁻¹ + (gap B c (k+ -a) j)⁻¹ := by
  apply inverse_midpoint (hd.trans_le (h₁ j hj)) (hd.trans_le (h₂ j hj))
  · simp only [gap_eq,inner_add_right,inner_neg_right]
    ring
  · simp only [gap_eq,inner_add_right,inner_neg_right]
    intro he
    exact ha (by linarith only [mul_left_cancel₀ hc.ne' he])

end BlochApprox.ND
