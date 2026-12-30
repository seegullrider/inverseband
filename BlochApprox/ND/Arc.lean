import BlochApprox.ND.Cosine

/-! Exact first moment of a centered arc on the one-dimensional torus. -/

open MeasureTheory Set Filter Real UnitAddTorus
open scoped Topology ENNReal ComplexConjugate

noncomputable section
namespace BlochApprox.ND.Quartic

local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

abbrev X := ND.Cell 1
abbrev Y := Signal 1
def pt (t : ℝ) : X := axis 0 t
def wave : C(X,ℂ) := mFourier (fun _ => 1)
def C₁ : Y := ⟨fun x => (wave x).re,Complex.continuous_re.comp wave.continuous⟩
def S₁ : Y := ⟨fun x => (wave x).im,Complex.continuous_im.comp wave.continuous⟩

theorem wave_pt (t : ℝ) : wave (pt t) = Complex.exp (↑(2*π*t)*Complex.I) := by
  rw [wave,pt,char_axis,fourier_coe_apply]
  push_cast
  congr 1
  ring

theorem c_pt (t : ℝ) : C₁ (pt t) = cos (2*π*t) := by
  change (wave (pt t)).re = _
  rw [wave_pt,Complex.exp_ofReal_mul_I_re]

theorem s_pt (t : ℝ) : S₁ (pt t) = sin (2*π*t) := by
  change (wave (pt t)).im = _
  rw [wave_pt,Complex.exp_ofReal_mul_I_im]

theorem period (F : X → ℝ) :
    (∫ x, F x) = ∫ t in Icc (-(1/2):ℝ) (1/2), F (pt t) := by
  let e := MeasurableEquiv.funUnique (Fin 1) UnitAddCircle
  rw [← (volume_preserving_funUnique (Fin 1) UnitAddCircle).symm _ |>.integral_comp' F,
    ← UnitAddCircle.integral_preimage (-(1/2)),integral_Icc_eq_integral_Ioc]
  norm_num
  congr 1
  ext t
  have h : e.symm (t:UnitAddCircle) = pt t := by
    ext i
    fin_cases i
    simp [e,pt,axis,MeasurableEquiv.funUnique,MeasurableEquiv.piUnique]
  rw [← h]
  rfl

open Classical in
def arc (m : ℝ) (x : X) : ℝ := if cos (π*m) ≤ C₁ x then 1 else 0

theorem arc_box (m : ℝ) : Box 1 (arc m) := by
  refine ⟨Measurable.ite (measurableSet_le measurable_const C₁.continuous.measurable)
    measurable_const measurable_const,fun x => ?_⟩
  unfold arc
  split <;> simp

theorem arc_integral {m : ℝ} (hm : m ∈ Icc (0:ℝ) 1) (F : X → ℝ) :
    (∫ x, arc m x * F x) = ∫ t in -(m/2)..m/2, F (pt t) := by
  obtain ⟨h₀,h₁⟩ := hm
  rw [period,intervalIntegral.integral_of_le (by linarith : -(m/2) ≤ m/2),
    ← integral_Icc_eq_integral_Ioc]
  let I := Icc (-(m/2)) (m/2)
  have hs : I ⊆ Icc (-(1/2)) (1/2) := Icc_subset_Icc (by linarith) (by linarith)
  unfold I at hs
  rw [← inter_eq_self_of_subset_right hs,← setIntegral_indicator measurableSet_Icc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have ht' : |t| ≤ 1/2 := abs_le.mpr ht
  have he : cos (π*m) ≤ C₁ (pt t) ↔ t ∈ I := by
    rw [c_pt,← cos_abs (2*π*t),Real.strictAntiOn_cos.le_iff_le
      (show π*m ∈ Icc 0 π from ⟨by positivity,mul_le_of_le_one_right pi_pos.le h₁⟩)
      (show |2*π*t| ∈ Icc 0 π from ⟨abs_nonneg _,by
        rw [abs_mul,abs_of_pos (show 0 < 2*π by positivity)]
        nlinarith [pi_pos]⟩)]
    rw [abs_mul,abs_of_pos (show 0 < 2*π by positivity),show 2*π*|t| = π*(2*|t|) by ring,
      mul_le_mul_iff_of_pos_left pi_pos]
    exact (show 2*|t| ≤ m ↔ |t| ≤ m/2 by constructor <;> intro h <;> linarith).trans abs_le
  simp only [arc,he,Set.indicator,I]
  split <;> simp


def envelope (m : ℝ) := sin (π*m) / π

theorem arc_mass {m : ℝ} (hm : m ∈ Icc (0:ℝ) 1) : (∫ x, arc m x) = m := by
  simpa [intervalIntegral.integral_const] using arc_integral hm (fun _ => 1)

theorem arc_moment {m : ℝ} (hm : m ∈ Icc (0:ℝ) 1) :
    (∫ x, arc m x * C₁ x) = envelope m := by
  rw [arc_integral hm]
  simp_rw [c_pt]
  let A (x : ℝ) := sin (2*π*x)/(2*π)
  have h (x : ℝ) : HasDerivAt A (cos (2*π*x)) x := by
    have hd := (((hasDerivAt_id' x).const_mul (2*π)).sin).div_const (2*π)
    simpa [A, mul_div_cancel_right₀ _ (show 2*π ≠ 0 by positivity)] using hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    ((by fun_prop : Continuous (fun x : ℝ => cos (2*π*x))).intervalIntegrable _ _)]
  unfold A envelope
  rw [show 2*π*(m/2) = π*m by ring,show 2*π*-(m/2) = -(π*m) by ring,sin_neg]
  ring

def first (f : X → ℝ) := ∫ x, f x * C₁ x
def second (f : X → ℝ) := ∫ x, f x * S₁ x

theorem box_mass {f : X → ℝ} (hf : Box 1 f) : (∫ x, f x) ∈ Icc (0:ℝ) 1 :=
  ⟨integral_nonneg fun x => (hf.2 x).1, by
    simpa using integral_mono hf.integrable (integrable_const (1:ℝ)) (fun x => (hf.2 x).2)⟩

theorem bathtub {f : X → ℝ} (hf : Box 1 f) :
    first f ≤ envelope (∫ x, f x) := by
  let m := ∫ x, f x
  let r := cos (π*m)
  have hm : m ∈ Icc (0:ℝ) 1 := box_mass hf
  have ha := arc_box m
  have h (x : X) : f x * C₁ x - f x * r ≤ arc m x * C₁ x - arc m x * r := by
    have h₀ := hf.2 x
    unfold arc r
    split <;> nlinarith [h₀.1,h₀.2]
  have le := integral_mono ((int_mul_signal hf.integrable C₁).sub (hf.integrable.mul_const r))
    ((int_mul_signal ha.integrable C₁).sub (ha.integrable.mul_const r)) h
  simp only [Pi.sub_apply,integral_sub (int_mul_signal hf.integrable C₁) (hf.integrable.mul_const r),
    integral_sub (int_mul_signal ha.integrable C₁) (ha.integrable.mul_const r),
    integral_mul_const] at le
  rw [arc_moment hm,arc_mass hm] at le
  exact (sub_le_sub_iff_right _).mp le

end BlochApprox.ND.Quartic
