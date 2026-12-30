import BlochApprox.ND.PlaneWave

/-! Constant trial state and global Lipschitz control of the loss. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

variable (B : BasisD d) (hc : 0 < c) (k : Mom d) (U : Signal d)

abbrev Domain := kineticFormDomain (freq B)

def cost (c : ℝ) (v : Domain B) : ℝ :=
  kineticForm (freq B) c k v + (⟪(v : Modes d), op U v⟫_ℂ).re

theorem cost_smul (c : ℝ) (a : ℂ) (v : Domain B) :
    cost B k U c (a • v) = ‖a‖ ^ 2 * cost B k U c v := by
  have h : shiftedKineticVector (freq B) k (a • v) =
      a • shiftedKineticVector (freq B) k v :=
    (shiftedKineticLinear (freq B) k).map_smul a v
  unfold cost kineticForm
  rw [h, norm_smul, Submodule.coe_smul_of_tower, map_smul, inner_smul_left, inner_smul_right,
    ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem one_dim_value (c : ℝ) (T : BlochSpaces (freq B) 0)
    (u : BlochState T) :
    sSup (range fun w : BlochState T => cost B k U c (w.val : Domain B)) =
      cost B k U c (u.val : Domain B) := by
  apply IsGreatest.csSup_eq
  refine ⟨mem_range_self u, ?_⟩
  rintro _ ⟨w,rfl⟩
  have hn : (u.val : T.1) ≠ 0 := norm_ne_zero_iff.mp (u.property.trans_ne one_ne_zero)
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one T.property hn w.val
  have hna : ‖a‖ = 1 := by
    have h := w.property
    rw [← ha, norm_smul, u.property, mul_one] at h
    exact h
  change cost B k U c (w.val : Domain B) ≤ cost B k U c (u.val : Domain B)
  rw [← ha, Submodule.coe_smul_of_tower, cost_smul, hna, one_pow, one_mul]

include hc in
private theorem E_le_unit (v : Domain B) (hv : ‖(v : Modes d)‖ = 1) :
    band B c k U 0 ≤ cost B k U c v := by
  let f := fun T : BlochSpaces (freq B) 0 =>
    sSup (range fun w : BlochState T => cost B k U c (w.val : Domain B))
  have hE : band B c k U 0 = sInf (range f) := by
    unfold band frameBand
    apply congrArg sInf
    apply congrArg (fun g : BlochSpaces (freq B) 0 → ℝ => range g)
    funext T
    apply congrArg sSup
    apply congrArg (fun g : BlochState T → ℝ => range g)
    funext w
    change _ = cost B k U c (w.val : Domain B)
    rw [cost,pair]
    rfl
  have hb : BddBelow (range f) := by
    refine ⟨-‖op U‖, ?_⟩
    rintro _ ⟨T,rfl⟩
    letI : Nontrivial T.1 := Module.nontrivial_of_finrank_pos (R := ℂ)
      (by rw [T.property]; omega)
    obtain ⟨w, hw⟩ := exists_ne (0 : T.1)
    let u : BlochState T := ⟨((‖w‖⁻¹ : ℝ) : ℂ) • w, by
      change ‖((‖w‖⁻¹ : ℝ) : ℂ) • w‖ = 1
      have hn : ‖((‖w‖⁻¹ : ℝ) : ℂ) • (w : T.1)‖ =
          ‖((‖w‖⁻¹ : ℝ) : ℂ)‖ * ‖w‖ := norm_smul _ w
      rw [hn, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]⟩
    let z : Domain B := u.val
    have hz : ‖(z : Modes d)‖ = 1 := u.property
    change -‖op U‖ ≤ f T
    dsimp only [f]
    rw [one_dim_value B k U c T u]
    have h := reInner_op_le (-(op U)) (z : Modes d)
    rw [ContinuousLinearMap.neg_apply, inner_neg_right, Complex.neg_re, norm_neg,
      hz, one_pow, mul_one] at h
    change -‖op U‖ ≤ cost B k U c z
    unfold cost kineticForm
    exact le_add_of_nonneg_of_le (by positivity) (neg_le.mp h)
  have hn : v ≠ 0 := by
    intro h
    rw [h, Submodule.coe_zero, norm_zero] at hv
    exact zero_ne_one hv
  let T : BlochSpaces (freq B) 0 :=
    ⟨Submodule.span ℂ {v}, finrank_span_singleton hn⟩
  let u : BlochState T := ⟨⟨v, Submodule.mem_span_singleton_self v⟩, hv⟩
  rw [hE]
  exact (csInf_le hb (mem_range_self T)).trans_eq (one_dim_value B k U c T u)

theorem e_mem : e d ∈ Domain B := by
  change Memℓp (mulCoeffs (fun i => ‖freq B i‖) (e d)) 2
  have he : mulCoeffs (fun i => ‖freq B i‖) (e d) = (0 : GridD d → ℂ) := by
    funext i
    by_cases h : i = 0
    · simp [mulCoeffs,h]
    · rw [mulCoeffs,e_off h,mul_zero]
      rfl
  rw [he]
  exact zero_mem_ℓp'

include hc in
theorem E_le_mean :
    band B c k U 0 ≤ c * ‖k‖^2 + (∫ x, U x) := by
  let v : Domain B := ⟨e d, e_mem B⟩
  have hn : ‖(v : Modes d)‖ = 1 := e_norm
  have hs : shiftedKineticVector (freq B) k v =
      (‖k‖ : ℂ) • (v : Modes d) := by
    apply Subtype.ext
    funext i
    change (‖freq B i + k‖ : ℂ) * e d i = (‖k‖ : ℂ) * e d i
    by_cases h : i = 0
    · rw [h,freq_zero,zero_add]
    · rw [e_off h,mul_zero,mul_zero]
  refine (E_le_unit B hc k U v hn).trans_eq ?_
  rw [cost, kineticForm, hs, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    hn, mul_one]
  change c * ‖k‖ ^ 2 + (⟪e d, op U (e d)⟫_ℂ).re = _
  rw [e_inner,op_e_zero,Complex.ofReal_re]


def loss (B : BasisD d) (c : ℝ) (k : Mom d) (v : Signal d) :=
  c * ‖k‖^2 - band B c k (-v) 0

include hc in
theorem loss_mean : (∫ x, U x) ≤ loss B c k U := by
  have h := E_le_mean B hc k (-U)
  simp only [ContinuousMap.neg_apply,integral_neg] at h
  unfold loss
  linarith

variable [NeZero d]
include hc

theorem loss_lip (v : Signal d) : |loss B c k U - loss B c k v| ≤ ‖U-v‖ := by
  rw [loss,loss,sub_sub_sub_cancel_left]
  simpa only [neg_sub_neg] using band_lip B hc k (-v) (-U) 0

theorem loss_continuousOn : ContinuousOn (fun q => loss B c q U) (zone B) :=
  (continuousOn_const.mul (continuous_norm.pow 2).continuousOn).sub
    (band_continuousOn B hc (-U) 0)

theorem loss_zero (hk : k ∈ zone B) : loss B c k 0 = 0 := by
  have hp := loss_mean B hc k 0
  simp only [ContinuousMap.zero_apply, integral_zero] at hp
  refine le_antisymm (sub_nonpos.mpr ?_) hp
  obtain ⟨v,hv,he⟩ := ground_eigen B hc k (-(0 : Signal d))
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    have hz : v = 0 := Subtype.ext (funext h)
    simp [hz] at hv
  have e := he j
  have ho : op (-(0 : Signal d)) = 0 := by rw [neg_zero]; exact map_zero potential
  rw [ho,ContinuousLinearMap.zero_apply,lp.coeFn_zero,Pi.zero_apply,add_zero] at e
  rw [← Complex.ofReal_injective (mul_right_cancel₀ hj e)]
  have hl := hk (-j)
  rw [freq_neg,sub_neg_eq_add,add_comm] at hl
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hl 2) hc.le

theorem loss_bound (hk : k ∈ zone B) : |loss B c k U| ≤ ‖U‖ := by
  simpa [loss_zero B hc k hk] using loss_lip B hc k U 0

end BlochApprox.ND
