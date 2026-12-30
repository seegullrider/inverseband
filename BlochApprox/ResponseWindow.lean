import BlochApprox.ResponseAverage
import BlochApprox.GroundLoss
import BlochApprox.ResponseReal

/-! Average the pointwise energy estimates on two positive-measure parts of the first Brillouin zone. -/

open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section
namespace BlochApprox.Harmonics.Response

local instance instResponseWindowPositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instResponseWindowLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {B : Momentum ≃L[ℝ] Momentum} {c d σ M b s : ℝ} {n : Grid}

structure Window (B : Momentum ≃L[ℝ] Momentum) (c d : ℝ) (n : Grid) (b : ℝ) where
  A : Set (BrillouinZone B)
  S : Set (BrillouinZone B)
  ma : MeasurableSet A
  ms : MeasurableSet S
  pa : 0 < (brillouinMeasure B).real A
  ps : 0 < (brillouinMeasure B).real S
  center : ∀ k ∈ A, Gap (invGap B c d k.val) n b ∧
    (∀ j ≠ 0, d ≤ kinetic B c k.val j) ∧ |invGap B c d k.val n| ≤ b
  edge : ∀ k ∈ S, Gap (invGap B c d k.val) n b ∧
    (∀ j ≠ 0, d ≤ kinetic B c k.val j) ∧ 1/2 ≤ invGap B c d k.val n

section Mean
variable {S : Set (BrillouinZone B)} {f g : BrillouinZone B → ℝ}

theorem mean_mono (hm : MeasurableSet S) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ k ∈ S, f k ≤ g k) : meanOn S f ≤ meanOn S g := by
  letI := brillouinMeasure_probability B
  apply div_le_div_of_nonneg_right _ measureReal_nonneg
  exact integral_mono_ae (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((ae_restrict_mem hm).mono h)

theorem mean_const (hp : 0 < (brillouinMeasure B).real S) (a : ℝ) :
    meanOn S (fun _ => a) = a := by
  letI := brillouinMeasure_probability B
  rw [meanOn,setIntegral_const,smul_eq_mul,mul_div_cancel_left₀ _ hp.ne']

theorem mean_add (S : Set (BrillouinZone B)) (hf : Continuous f) (hg : Continuous g) :
    meanOn S (fun k => f k + g k) = meanOn S f + meanOn S g := by
  letI := brillouinMeasure_probability B
  unfold meanOn
  rw [integral_add (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),add_div]

theorem mean_sub (S : Set (BrillouinZone B)) (hf : Continuous f) (hg : Continuous g) :
    meanOn S (fun k => f k - g k) = meanOn S f - meanOn S g := by
  letI := brillouinMeasure_probability B
  unfold meanOn
  rw [integral_sub (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),sub_div]

theorem mean_le (hm : MeasurableSet S) (hp : 0 < (brillouinMeasure B).real S)
    (hf : Continuous f) {a : ℝ} (h : ∀ k ∈ S, f k ≤ a) : meanOn S f ≤ a :=
  (mean_mono hm hf continuous_const h).trans_eq (mean_const hp a)

theorem le_mean (hm : MeasurableSet S) (hp : 0 < (brillouinMeasure B).real S)
    (hf : Continuous f) {a : ℝ} (h : ∀ k ∈ S, a ≤ f k) : a ≤ meanOn S f :=
  (mean_const hp a).symm.trans_le (mean_mono hm continuous_const hf h)

theorem abs_mean (hm : MeasurableSet S) (hp : 0 < (brillouinMeasure B).real S)
    (hf : Continuous f) {a : ℝ} (h : ∀ k ∈ S, |f k| ≤ a) : |meanOn S f| ≤ a :=
  abs_le.mpr ⟨le_mean hm hp hf (fun k hk => (abs_le.mp (h k hk)).1),
    mean_le hm hp hf (fun k hk => (abs_le.mp (h k hk)).2)⟩
end Mean

namespace Window
variable (P : Window B c d n b) (hc : 0 < c) (hd : 0 < d) (hσ : 0 < σ)
include hc hd

theorem control (U : BoundedCellSource M) {t : ℝ} (hx : Size (field B σ d U) t) :
    mass U/d ≤ avg B c d hσ P.A U ∧ avg B c d hσ P.S U ≤ t := by
  have h := continuous_loss B d hc hσ U
  exact ⟨le_mean P.ma P.pa h (fun k _ => (loss_bounds B hc hd hσ U k hx).1),
    mean_le P.ms P.ps h (fun k _ => (loss_bounds B hc hd hσ U k hx).2)⟩

theorem estimate (U : BoundedCellSource M) (hx : Size (field B σ d U) b) :
    |avg B c d hσ P.A U - mass U/d| ≤ 8*b^3 ∧
    ‖field B σ d U n‖^2/2 - 7*b^3 ≤ avg B c d hσ P.S U - mass U/d ∧
    avg B c d hσ P.S U - mass U/d ≤ ‖field B σ d U n‖^2 + 7*b^3 := by
  have h (k : BrillouinZone B) (g : Gap (invGap B c d k.val) n b)
      (hk : ∀ j ≠ 0, d ≤ kinetic B c k.val j) :=
    (loss_sol B hc hd hσ U k hx g hk).elim fun _ hu =>
      local_expansion g hu.1 (field_neg B σ d U n) hu.2
        (show field B σ d U 0 = ((mass U / d : ℝ) : ℂ) by
          rw [field_zero,Complex.ofReal_div])
  have hf := continuous_loss B d hc hσ U
  have hw := hf.sub (continuous_const (y:=mass U/d))
  have he (k) (hk : k ∈ P.S) :=
    (h k (P.edge k hk).1 (P.edge k hk).2.1).2 (P.edge k hk).2.2
  have ha := abs_mean P.ma P.pa hw
    (fun k hk => (h k (P.center k hk).1 (P.center k hk).2.1).1 (P.center k hk).2.2)
  have hl := le_mean P.ms P.ps hw (fun k hk => (he k hk).1)
  have hr := mean_le P.ms P.ps hw (fun k hk => (he k hk).2)
  rw [mean_sub _ hf continuous_const,mean_const P.pa] at ha
  rw [mean_sub _ hf continuous_const,mean_const P.ps] at hl hr
  exact ⟨ha,hl,hr⟩

end Window
end BlochApprox.Harmonics.Response

#print axioms BlochApprox.Harmonics.Response.Window.control
#print axioms BlochApprox.Harmonics.Response.Window.estimate
