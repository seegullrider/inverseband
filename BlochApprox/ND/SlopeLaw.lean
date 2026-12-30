import BlochApprox.ND.LossLower
import BlochApprox.ND.BandDistance

/-! The slope obstruction for genuine ordered Bloch bands. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

variable (B : BasisD d) {G : Signal d} {G' : Fin d → Signal d} {O : Set (Mom d)}

theorem shift_box {U : ND.Cell d → ℝ} (hU : Admissible M U) :
    Box (2*M) (fun x => M - U x) := by
  refine ⟨measurable_const.sub hU.1,fun x => ?_⟩
  have h := hU.2 x
  rw [Real.norm_eq_abs,abs_le] at h
  change M - U x ∈ Icc 0 (2*M)
  constructor <;> linarith

theorem shift_cap {g : ND.Cell d → ℝ} (hg : Box (2*M) g) :
    Admissible M (fun x => M - g x) := by
  refine ⟨measurable_const.sub hg.1,fun x => ?_⟩
  rw [Real.norm_eq_abs,abs_le]
  change -M ≤ M - g x ∧ M - g x ≤ M
  constructor <;> linarith [(hg.2 x).1,(hg.2 x).2]

theorem shift_slope {U : ND.Cell d → ℝ} {L : ℝ} (h : Slope U L) :
    Slope (fun x => M - U x) L := by
  intro x i t
  rw [sub_sub_sub_cancel_left,norm_sub_rev]
  exact h x i t

variable [NeZero d] (hc : 0 < c)
include hc

theorem loss_shift (hg : (∫ x, G x) = 1) (M : ℝ) (k : Mom d)
    {U : ND.Cell d → ℝ} (hU : Integrable U) :
    loss B c k (field G (fun x => M - U x)) =
      c * ‖k‖^2 + M - band B c k (field G U) 0 := by
  rw [field_sub G (integrable_const _) hU,field_constant,hg,mul_one,loss,neg_sub,
    show field G U - ContinuousMap.const (ND.Cell d) M =
      ContinuousMap.const (ND.Cell d) (-M) + field G U from sub_eq_neg_add _ _,band_shift B hc]
  ring

theorem lossDist_eq (hg : (∫ x, G x) = 1) (M : ℝ) (O : Set (Mom d))
    {U V : ND.Cell d → ℝ} (hU : Integrable U) (hV : Integrable V) :
    lossDist B c O (field G (fun x => M - U x)) (field G (fun x => M - V x)) =
      Real.sqrt (errorSq B c G O U V 0) := by
  unfold lossDist errorSq spectralError
  simp_rw [loss_shift B hc hg M _ hU,loss_shift B hc hg M _ hV,sub_sub_sub_cancel_left,
    sub_sq_comm (band B c _ (field G V) 0)]

/-- Arbitrary dimension, arbitrary positive-measure window, a single target
of prescribed small mass, and every nonempty initial band block. -/
theorem slope_lower (hM : 0 < M) (hG : Smooth1 G G') (hn : ¬Flat G) (hg : (∫ x, G x) = 1)
    (hO : MeasurableSet O) (ho : O ⊆ zone B) (hp : 0 < volume O) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : ND.Cell d → ℝ, Admissible M V ∧ 0 < (∫ x, M - V x) ∧ (∫ x, M - V x) < ε ∧
    ∃ b > 0, ∀ U, Admissible M U → ∀ L : ℝ, 0 ≤ L → Slope U L → ∀ N : ℕ, 0 < N →
      b / (Real.sqrt N * (1+L)^2) ≤ rms B c G O U V N := by
  obtain ⟨g,hb,hm,hm',a,ha,h⟩ := loss_lower B hc ho hO hp hG hn hg (by positivity : 0 < 2*M) hε
  let V := fun x => M - g x
  have hv : Admissible M V := shift_cap hb
  have he : (fun x => M - V x) = g := by ext x; simp [V]
  have hx := zone_real_pos B
  refine ⟨V,hv,by rwa [show (∫ x, M - V x) = ∫ x, g x by rw [he]],
    by rwa [show (∫ x, M - V x) = ∫ x, g x by rw [he]],
    a / Real.sqrt (volume.real (zone B)),by positivity,fun U hU L hL hs N hN => ?_⟩
  have hl := h _ (shift_box hU) L hL (shift_slope hs)
  have he' := lossDist_eq B hc hg M O hU.integrable hv.integrable
  rw [he] at he'
  rw [he'] at hl
  have hs' := hl.trans (mul_le_mul_of_nonneg_right (rms_first B c G O U V hN) (sq_nonneg _))
  rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  exact hs'.trans_eq (by ring)

end BlochApprox.ND
