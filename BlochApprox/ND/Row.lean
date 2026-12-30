import BlochApprox.ND.Reduced
import BlochApprox.ND.Ground

/-! Identification of the small branch with the actual ground eigenvalue.
No differentiability of a choice of ground states is assumed. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

def origin : Modes d →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u => (u 0).re
      map_add' := by intro u v; rfl
      map_smul' := by
        intro a u
        change (a • u 0).re = a * (u 0).re
        rw [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
        ring }
    1 (fun u => by
      rw [one_mul]
      exact (Complex.abs_re_le_norm (u 0)).trans
        (lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) u 0))

theorem origin_bound (u : Modes d) : |origin u| ≤ ‖u‖ :=
  (Complex.abs_re_le_norm (u 0)).trans
    (lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) u 0)

def energy (v : Signal d) (w : Modes d) := origin (op v (e d + w))

theorem energy_lip (v : Signal d) (w z : Modes d) :
    |energy v w - energy v z| ≤ ‖v‖ * ‖w-z‖ := by
  rw [energy,energy,← map_sub,← map_sub,add_sub_add_left_eq_sub]
  exact (origin_bound _).trans (op_bound _ _)

variable (B : BasisD d) {δ : ℝ} (hδ : 0 < δ) (k : Mom d)

theorem row_reduced (hk : Separated B c k δ) (v : Signal d) (u : Modes d) (s : ℝ)
    (row : ∀ j, (kinetic B c k j : ℂ) * u j + op (-v) u j =
      ((c * ‖k‖^2 - s : ℝ) : ℂ) * u j) :
    op v u 0 = (s:ℂ) * u 0 ∧
    u - (u 0) • e d = reduced B c hδ k (op v u - s • u) := by
  have r (j : GridD d) : (gap B c k j : ℂ) * u j = op v u j - (s:ℂ) * u j := by
    have h := row j
    rw [op_neg,ContinuousLinearMap.neg_apply,lp.coeFn_neg,Pi.neg_apply,Complex.ofReal_sub] at h
    rw [gap,Complex.ofReal_sub]
    linear_combination h
  constructor
  · have h := r 0
    rw [gap,kinetic,freq_zero,zero_add,sub_self,Complex.ofReal_zero,zero_mul] at h
    exact sub_eq_zero.mp h.symm
  apply Subtype.ext
  funext j
  by_cases hj : j = 0
  · subst j
    change u 0 - u 0 * e d 0 = reduced B c hδ k (op v u - s • u) 0
    rw [e_zero,mul_one,sub_self,reduced_zero]
  rw [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,e_off hj,smul_zero,sub_zero,
    reduced_apply,weight_eq B c hk hj,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,
    Complex.real_smul,← r j,Complex.ofReal_inv]
  exact (inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (hδ.trans_le (hk j hj)).ne') _).symm

theorem no_pure_tail (v : Signal d) (u : Modes d) (s : ℝ) (hs : |s| ≤ ‖v‖)
    (h : 3*‖v‖ < δ) (hu : u = reduced B c hδ k (op v u - s • u)) : u = 0 := by
  by_contra hn
  have hb : ‖u‖ ≤ δ⁻¹ * ‖op v u - s • u‖ :=
    (congrArg norm hu).le.trans (reduced_bound B c hδ k _)
  rw [le_inv_mul_iff₀ hδ] at hb
  have hl := norm_sub_le (op v u) (s • u)
  rw [norm_smul,Real.norm_eq_abs] at hl
  linarith only [hb,hl,op_bound v u,mul_le_mul_of_nonneg_right hs (norm_nonneg u),
    mul_lt_mul_of_pos_right h (norm_pos_iff.mpr hn),mul_nonneg (norm_nonneg v) (norm_nonneg u)]

theorem actual_fixed_point [NeZero d] (hc : 0 < c) (hk : k ∈ zone B)
    (hsep : Separated B c k δ) (v : Signal d) (h : 3*‖v‖ < δ) :
    ∃ w : Modes d, energy v w = loss B c k v ∧
      w = reduced B c hδ k (op v (e d+w) - energy v w • w) := by
  let s := loss B c k v
  have hs : |s| ≤ ‖v‖ := loss_bound B hc k v hk
  obtain ⟨u,hu,he⟩ := ground_eigen B hc k (-v)
  rw [show band B c k (-v) 0 = c * ‖k‖^2 - s by unfold s loss; ring] at he
  have hp : u 0 ≠ 0 := by
    intro hz
    have hr := (row_reduced B hδ k hsep v u s he).2
    rw [hz,zero_smul,sub_zero] at hr
    exact norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero) (no_pure_tail B hδ k v u s hs h hr)
  let z := (u 0)⁻¹ • u
  have hz : z 0 = 1 := inv_mul_cancel₀ hp
  have he' (j : GridD d) : (kinetic B c k j : ℂ) * z j + op (-v) z j =
      ((c * ‖k‖^2 - s : ℝ) : ℂ) * z j := by
    unfold z
    rw [map_smul,lp.coeFn_smul,lp.coeFn_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    linear_combination (u 0)⁻¹ * he j
  obtain ⟨hne,hr⟩ := row_reduced B hδ k hsep v z s he'
  rw [hz,mul_one] at hne
  rw [hz,one_smul] at hr
  have hs' : energy v (z-e d) = s := by
    rw [energy,add_sub_cancel]
    change (op v z 0).re = s
    rw [hne,Complex.ofReal_re]
  have hre : reduced B c hδ k (e d) = 0 := by
    apply Subtype.ext
    funext j
    change reduced B c hδ k (e d) j = 0
    by_cases hj : j = 0
    · rw [hj,reduced_zero]
    · rw [reduced_apply,e_off hj,mul_zero]
  refine ⟨z-e d,hs',?_⟩
  rw [hs',add_sub_cancel,smul_sub,sub_sub_eq_add_sub,map_sub,map_add,
    ← Complex.coe_smul s (e d),map_smul (reduced B c hδ k) (s:ℂ) (e d),hre,smul_zero,add_zero]
  simpa only [map_sub] using hr

/-- Compare an arbitrary normalized ground state to the implicit solution.
Only the implicit solution needs to be in a small ball. -/
theorem identify_loss [NeZero d] (hc : 0 < c) (hk : k ∈ zone B)
    (hsep : Separated B c k δ) (v : Signal d) (h : 3*‖v‖ < δ)
    (w : Modes d) (hw : ‖w‖ ≤ 1)
    (he : w = reduced B c hδ k (op v (e d+w) - energy v w • w)) :
    loss B c k v = energy v w := by
  obtain ⟨z,hz,hz'⟩ := actual_fixed_point B hδ k hc hk hsep v h
  have hs : |energy v z| ≤ ‖v‖ := by rw [hz]; exact loss_bound B hc k v hk
  have eq : z-w = reduced B c hδ k
      (op v (z-w) - energy v z • (z-w) - (energy v z - energy v w) • w) := by
    have hsub := congrArg₂ HSub.hSub hz' he
    rw [← map_sub] at hsub
    refine hsub.trans (congrArg _ ?_)
    rw [map_add,map_add,map_sub,smul_sub,sub_smul]
    abel
  have hl := (congrArg norm eq).le.trans (reduced_bound B c hδ k _)
  rw [le_inv_mul_iff₀ hδ] at hl
  have h₁ : ‖energy v z • (z-w)‖ ≤ ‖v‖ * ‖z-w‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
  have h₂ : ‖(energy v z - energy v w) • w‖ ≤ ‖v‖ * ‖z-w‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hw).trans (energy_lip _ _ _)
  have hh := hl.trans (norm_sub_le _ _)
  have hwz : z = w := by
    by_contra hn
    linarith only [hh,h₁,h₂,op_bound v (z-w),norm_sub_le (op v (z-w)) (energy v z • (z-w)),
      mul_lt_mul_of_pos_right h (norm_sub_pos_iff.mpr hn)]
  rw [← hwz,hz]

end BlochApprox.ND
