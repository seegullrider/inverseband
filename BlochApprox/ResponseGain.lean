import BlochApprox.ResponseWindow
import BlochApprox.ScoreLipschitz

/-! Compare the score of a finite candidate with those of both admissible perturbations.
The mean of the approximating function is unconstrained within the amplitude bound. -/

open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section
namespace BlochApprox.Harmonics.Response

local instance instResponseGainPositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instResponseGainLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {B : Momentum ≃L[ℝ] Momentum} {c d σ M b s G t z : ℝ} {n : Grid}

namespace Window
variable (P : Window B c d n b) (hc : 0 < c) (hd : 0 < d) (hσ : 0 < σ)
include hc hd

theorem variations (U V W : BoundedCellSource M)
    (hx : Size (field B σ d U) b) (hv : Size (field B σ d V) b)
    (hw : Size (field B σ d W) b) {H : Seq}
    (ev : field B σ d V = field B σ d U + H)
    (ew : field B σ d W = field B σ d U - H)
    (hz : H 0 = 0) (hs : 0 ≤ s) (hh : Size H (b*s)) :
    let a := avg B c d hσ P.A (M := M)
    let e := avg B c d hσ P.S (M := M)
    |a V - a U| ≤ 22*b^2*s ∧ |a W - a U| ≤ 22*b^2*s ∧
    |(a V - a U) + (a W - a U)| ≤ 128*b^3*s^2 ∧
    ‖H n‖^2 - 126*b^3*s^2 ≤ (e V - e U) + (e W - e U) := by
  have hn : H (-n) = conj (H n) := by
    have he : H = field B σ d V - field B σ d U := by rw [ev,add_sub_cancel_left]
    rw [he,Pi.sub_apply,Pi.sub_apply,field_neg,field_neg,map_sub]
  have all (k : BrillouinZone B) (g : Gap (invGap B c d k.val) n b)
      (hk : ∀ j ≠ 0, d ≤ kinetic B c k.val j) :
      let l := fun T : BoundedCellSource M => loss B c d hσ T k
      |l V - l U| ≤ 22*b^2*s ∧ |l W - l U| ≤ 22*b^2*s ∧
      (|invGap B c d k.val n| ≤ b → |(l V-l U)+(l W-l U)| ≤ 128*b^3*s^2) ∧
      (1/2 ≤ invGap B c d k.val n → ‖H n‖^2-126*b^3*s^2 ≤ (l V-l U)+(l W-l U)) := by
    obtain ⟨u,hu,h₁⟩ := loss_sol B hc hd hσ U k hx g hk
    obtain ⟨v,hv',h₂⟩ := loss_sol B hc hd hσ V k hv g hk
    obtain ⟨w,hw',h₃⟩ := loss_sol B hc hd hσ W k hw g hk
    rw [ev] at hv'
    rw [ew,sub_eq_add_neg] at hw'
    exact ⟨jump_real g hu hv' hs hh hz h₁ h₂,
      jump_real g hu hw' hs hh.neg (by simp [hz]) h₁ h₃,
      local_pair g hu hv' hw' hs hh hn h₁ h₂ h₃⟩
  have ha (k) (hk : k ∈ P.A) := all k (P.center k hk).1 (P.center k hk).2.1
  have he (k) (hk : k ∈ P.S) := all k (P.edge k hk).1 (P.edge k hk).2.1
  have f := continuous_loss B d hc hσ (M:=M)
  have fv := (f V).sub (f U)
  have fw := (f W).sub (f U)
  have a₁ := abs_mean P.ma P.pa fv (fun k hk => (ha k hk).1)
  have a₂ := abs_mean P.ma P.pa fw (fun k hk => (ha k hk).2.1)
  have a₃ := abs_mean P.ma P.pa (fv.add fw)
    (fun k hk => (ha k hk).2.2.1 (P.center k hk).2.2)
  have a₄ := le_mean P.ms P.ps (fv.add fw)
    (fun k hk => (he k hk).2.2.2 (P.edge k hk).2.2)
  rw [mean_add _ fv fw] at a₃ a₄
  rw [mean_sub _ (f V) (f U)] at a₁ a₃ a₄
  rw [mean_sub _ (f W) (f U)] at a₂ a₃ a₄
  exact ⟨a₁,a₂,a₃,a₄⟩

theorem gain (q : Scale G t b z)
    (hsize : ∀ U : BoundedCellSource M, Size (field B σ d U) (G*(mass U/d)))
    (U : BoundedCellSource M)
    (hhigh : 2*t*z^2 ≤ objective B c d G t hσ P.A P.S U) :
    let F := objective B c d G t hσ P.A P.S (M:=M)
    mass U/d ≤ 2*t ∧ z ≤ ‖field B σ d U n‖ ∧
    ∀ (V W : BoundedCellSource M) (H : Seq) (s : ℝ),
    field B σ d V = field B σ d U + H →
    field B σ d W = field B σ d U - H →
    H 0 = 0 → 0 ≤ s → Size H (G*(mass U/d)*s) → z*s ≤ ‖H n‖ →
    F U + t*z^2*s^2/4 ≤ F V ∨ F U + t*z^2*s^2/4 ≤ F W := by
  have hm := div_nonneg (mass_nonneg U) hd.le
  have hg := q.gp
  have ht := q.time
  have hz := q.pos
  have cc := P.control hc hd hσ U (hsize U)
  have hA := q.mass_cap hm cc.1 cc.2 ((by positivity : 0 ≤ 2*t*z^2).trans hhigh)
  have hm' := cc.1.trans hA
  have hb : G*(mass U/d) ≤ b := by
    rw [q.link]
    nlinarith [mul_le_mul_of_nonneg_left hm' hg.le]
  have hx := (hsize U).mono hb
  have hest := P.estimate hc hd hσ U hx
  refine ⟨hm',q.detect hest.1 hest.2.2 hhigh (norm_nonneg _),?_⟩
  intro V W H s ev ew h0 hs hh hy
  have eqv : mass V/d = mass U/d := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_div,Complex.ofReal_div,← field_zero B σ,← field_zero B σ,ev,
      Pi.add_apply,h0,add_zero]
  have eqw : mass W/d = mass U/d := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_div,Complex.ofReal_div,← field_zero B σ,← field_zero B σ,ew,
      Pi.sub_apply,h0,sub_zero]
  have hv := (hsize V).mono (show G*(mass V/d) ≤ b by rw [eqv]; exact hb)
  have hw := (hsize W).mono (show G*(mass W/d) ≤ b by rw [eqw]; exact hb)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := P.variations hc hd hσ U V W hx hv hw ev ew h0 hs
    (hh.mono (mul_le_mul_of_nonneg_right hb hs))
  exact q.improve hs (hm.trans cc.1) hA h₁ h₂ h₃ h₄ hy

end Window
end BlochApprox.Harmonics.Response

#print axioms BlochApprox.Harmonics.Response.Window.variations
#print axioms BlochApprox.Harmonics.Response.Window.gain
