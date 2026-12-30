import BlochApprox.ND.Bands

/-! The constant wave and its coupling to the complementary space. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

local instance plane_two : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩

def e (d : ℕ) : Modes d := lp.single 2 0 1

@[simp] theorem e_zero : e d 0 = 1 := by simp [e,lp.single_apply_self]

theorem e_off {j : GridD d} (hj : j ≠ 0) : e d j = 0 :=
  lp.single_apply_ne _ _ _ hj

@[simp] theorem e_norm : ‖e d‖ = 1 := by
  rw [e,lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),norm_one]

theorem e_inner (u : Modes d) : ⟪e d,u⟫_ℂ = u 0 := by
  rw [e,lp.inner_single_left]
  simp [RCLike.inner_apply]

theorem fourier_orth (j l : GridD d) :
    (∫ x, UnitAddTorus.mFourier (-j) x * UnitAddTorus.mFourier l x) =
      if j = l then (1:ℂ) else 0 := by
  rw [volumeD]
  have h := orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier j l
  simp only [UnitAddTorus.mFourierLp,ContinuousMap.inner_toLp,← UnitAddTorus.mFourier_neg] at h
  simpa only [mul_comm (UnitAddTorus.mFourier (-j) _)] using h

theorem e_wave : fourierD.symm (e d) =ᵐ[volume] fun _ => (1 : ℂ) := by
  let f : C(ND.Cell d,ℂ) := 1
  let u := ContinuousMap.toLp 2 volume ℂ f
  have hu : u =ᵐ[volume] fun _ => (1:ℂ) := ContinuousMap.coeFn_toLp volume f
  have he : fourierD u = e d := by
    apply Subtype.ext
    funext j
    rw [fourierD_apply]
    have hi : (∫ x, UnitAddTorus.mFourier (-j) x * u x) =
        ∫ x, UnitAddTorus.mFourier (-j) x * UnitAddTorus.mFourier (0 : GridD d) x := by
      apply integral_congr_ae
      filter_upwards [hu] with x hx
      rw [hx,UnitAddTorus.mFourier_zero]
      rfl
    rw [hi,fourier_orth,e,lp.single_apply,Pi.single_apply]
  rw [← he,LinearIsometryEquiv.symm_apply_apply]
  exact hu

theorem op_e_wave (v : Signal d) :
    fourierD.symm (op v (e d)) =ᵐ[volume] fun x => (v x : ℂ) := by
  rw [op_wave]
  filter_upwards [mulWave_ae v (fourierD.symm (e d)),e_wave (d := d)] with x hx hu
  rw [hx,hu,mul_one]

theorem op_e_zero (v : Signal d) : op v (e d) 0 = ((∫ x, v x : ℝ) : ℂ) := by
  have h := fourierD_apply (fourierD.symm (op v (e d))) 0
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  rw [h,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [op_e_wave v] with x hx
  simp [hx,UnitAddTorus.mFourier_zero]

theorem flat_of_no_mode (v : Signal d) (h : ∀ j : GridD d, j ≠ 0 → op v (e d) j = 0) :
    ∃ a : ℝ, v = ContinuousMap.const (ND.Cell d) a := by
  let a := ∫ x, v x
  have eq : op v (e d) = (a:ℂ) • e d := by
    apply Subtype.ext
    funext j
    change op v (e d) j = (a:ℂ) * e d j
    by_cases hj : j = 0
    · rw [hj,e_zero,mul_one,op_e_zero]
    · rw [h _ hj,e_off hj,mul_zero]
  have he := op_e_wave v
  rw [eq,map_smul] at he
  have ae : (fun x => v x) =ᵐ[volume] fun _ => a := by
    filter_upwards [he,Lp.coeFn_smul (a:ℂ) (fourierD.symm (e d)),e_wave (d := d)]
      with x hf hg hh
    rw [hg,Pi.smul_apply,hh,smul_eq_mul,mul_one] at hf
    exact Complex.ofReal_injective hf.symm
  exact ⟨a,ContinuousMap.ext (congrFun (Measure.eq_of_ae_eq ae v.continuous continuous_const))⟩

end BlochApprox.ND
