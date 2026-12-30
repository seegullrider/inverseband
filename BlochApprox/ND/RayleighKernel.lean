import BlochApprox.ND.Expectation
import BlochApprox.ND.Jackson

/-! Positive averaging with one derivative on each side of the quadratic form. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

open SineKernel

theorem field_swap (G K : Signal d) (V : ND.Cell d → ℝ) :
    field G (field K V) = field K (field G V) := by
  have he : field K G = field G K := by
    ext x
    rw [field_comm K G,field_apply ((K.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)))]
  rw [field_assoc,field_assoc,he]

theorem expect_average (u : Modes d) (v K : Signal d) :
    expect u (field K v) = field K (energyShift u v) 0 := by
  let f := fun y => K y • shift (-y) v
  have hf : Integrable f volume :=
    (K.continuous.smul ((continuous_shift v).comp continuous_neg)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : field K v = ∫ y, f y := by
    ext x
    rw [field_comm,ContinuousMap.integral_apply hf]
    simp only [f,ContinuousMap.smul_apply,shift_apply,sub_eq_add_neg,smul_eq_mul]
  rw [he,← ContinuousLinearMap.integral_comp_comm _ hf,field_comm]
  simp only [f,map_smul,smul_eq_mul,energyShift,ContinuousMap.coe_mk,zero_sub]

def FieldSlope (v : Signal d) (L : ℝ) : Prop :=
  ∀ (i : Fin d) (s : ℝ), ‖shift (axis i s) v - v‖ ≤ L * |s|

theorem smooth_slope {G : Signal d} {G' : Fin d → Signal d} (hG : Smooth1 G G') :
    FieldSlope G ‖G'‖ := by
  intro i s
  have hd (x : ℝ) := shift_deriv hG i 0 x
  have hb (x : ℝ) (_ : x ∈ (univ : Set ℝ)) :
      ‖shift (0 + axis i x) (G' i)‖ ≤ ‖G'‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    exact fun y => ((G' i).norm_coe_le_norm _).trans (norm_le_pi_norm G' i)
  have hl := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivWithinAt) hb convex_univ (mem_univ 0) (mem_univ s)
  simpa [Real.norm_eq_abs] using hl

theorem convolved_slope {G : Signal d} {G' : Fin d → Signal d} (hG : Smooth1 G G')
    {V : ND.Cell d → ℝ} (hv : Admissible M V) : FieldSlope (field G V) (M * ‖G'‖) := by
  intro i s
  unfold field
  rw [← smooth_shift,← map_sub]
  have hm := (norm_nonneg _).trans (hv.2 0)
  exact (smooth_bound hv _).trans ((mul_le_mul_of_nonneg_left (smooth_slope hG i s) hm).trans_eq
    (mul_assoc _ _ _).symm)

theorem rayleigh_jackson (B : BasisD d) (u : Domain B) (hu : ‖(u : Modes d)‖ = 1)
    {L R : ℝ} (hL : 0 ≤ L) (hR : ‖zeroMomentumVector (freq B) u‖ ≤ R)
    {v : Signal d} (hv : FieldSlope v L) (p : ℕ) :
    ‖expect u (field (tensor d p) v) - expect u v‖ ≤
      d * (waveFactor B * R * L) * factor p := by
  have hr := (norm_nonneg _).trans hR
  have hb := waveFactor_nonneg B
  let F := energyShift u v
  have he (i : Fin d) (x : ND.Cell d) (t : UnitAddCircle) :
      ‖F (x + axis i t) + F (x + axis i (-t)) - 2 * F x‖ ≤
        2 * (waveFactor B * R * L) * defect1 t := by
    obtain ⟨s,rfl,hs⟩ := small_lift t
    have hw := (wave_step B u i s).trans (mul_le_mul_of_nonneg_left hR (by positivity))
    rw [show axis i (-(s:UnitAddCircle)) = -axis i s by simp [axis,Pi.single_neg]]
    apply (energyShift_bound _ hu v x (axis i s)).trans
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)) (hv i s)
      (norm_nonneg _) (by positivity)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*(waveFactor B*R*L)))
    apply le_of_eq
    ring_nf
    rw [sq_abs]
    ring
  have h := jackson_of_bound (by positivity) he p
  rw [expect_average,show expect u v = F 0 by simp [F,energyShift]]
  exact ((field (tensor d p) F - F).norm_coe_le_norm 0).trans h

end BlochApprox.ND
