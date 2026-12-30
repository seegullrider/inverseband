import BlochApprox.ND.Bernstein
import BlochApprox.ND.Ground

/-! A uniform translation modulus for the states in a bounded kinetic-energy ball. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

open UnitAddTorus

local instance wshift_two : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
local instance wshift_one : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

def translateWave (a : ND.Cell d) (u : Modes d) : Modes d :=
  fourierD (Lp.compMeasurePreserving _ (measurePreserving_add_right volume a) (fourierD.symm u))

theorem translateWave_norm (a : ND.Cell d) (u : Modes d) : ‖translateWave a u‖ = ‖u‖ := by
  rw [translateWave,LinearIsometryEquiv.norm_map,Lp.norm_compMeasurePreserving,
    LinearIsometryEquiv.norm_map]

theorem translateWave_ae (a : ND.Cell d) (u : Modes d) :
    fourierD.symm (translateWave a u) =ᵐ[volume] fun x => fourierD.symm u (x+a) := by
  rw [translateWave,LinearIsometryEquiv.symm_apply_apply]
  exact Lp.coeFn_compMeasurePreserving _ _

theorem translateWave_apply (a : ND.Cell d) (u : Modes d) (j : GridD d) :
    translateWave a u j = mFourier j a * u j := by
  have h (w : Modes d) : w j = ∫ x, mFourier (-j) x * fourierD.symm w x :=
    (congrArg (fun z : Modes d => z j) (fourierD.apply_symm_apply w)).symm.trans
      (fourierD_apply _ j)
  rw [h (translateWave a u),h u,← integral_const_mul,
    ← integral_add_right_eq_self (fun x => mFourier j a * (mFourier (-j) x * fourierD.symm u x)) a]
  have e : mFourier j a * mFourier (-j) a = 1 := by
    rw [mFourier_neg,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    simp [mFourier,norm_prod,fourier_apply]
  apply integral_congr_ae
  filter_upwards [translateWave_ae a u] with x hx
  rw [hx,char_add]
  linear_combination -mFourier (-j) x * fourierD.symm u (x+a) * e

theorem phase_bound (n : ℤ) (s : ℝ) :
    ‖fourier n (s : UnitAddCircle) - 1‖ ≤ 2 * Real.pi * |(n:ℝ)| * |s| := by
  let f := fun x : ℝ => fourier n (x : UnitAddCircle)
  let f' := fun x : ℝ => 2 * (Real.pi:ℂ) * Complex.I * (n:ℂ) / (1:ℝ) * f x
  have h (x : ℝ) : HasDerivAt f (f' x) x := hasDerivAt_fourier 1 n x
  have hb (x : ℝ) (_ : x ∈ (univ : Set ℝ)) : ‖f' x‖ ≤ 2 * Real.pi * |(n:ℝ)| := by
    simp only [f',f,Complex.ofReal_one,div_one,norm_mul,Complex.norm_I,Complex.norm_ofNat,
      Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,fourier_apply,Circle.norm_coe,mul_one]
    simp [← Complex.ofReal_intCast,Real.norm_eq_abs]
  have hl := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (h x).hasDerivWithinAt) hb convex_univ (mem_univ 0) (mem_univ s)
  simpa [f,Real.norm_eq_abs] using hl

def waveFactor (B : BasisD d) := 2 * Real.pi * ‖B.symm.toContinuousLinearMap‖

theorem waveFactor_nonneg (B : BasisD d) : 0 ≤ waveFactor B := by unfold waveFactor; positivity

theorem wave_step (B : BasisD d) (u : Domain B) (i : Fin d) (s : ℝ) :
    ‖translateWave (axis i s) (u : Modes d) - (u : Modes d)‖ ≤
      waveFactor B * |s| * ‖zeroMomentumVector (freq B) u‖ := by
  let L := waveFactor B * |s|
  have hL : 0 ≤ L := mul_nonneg (waveFactor_nonneg _) (abs_nonneg _)
  let w := zeroMomentumVector (freq B) u
  have hn : ‖L • w‖ = L * ‖w‖ := by rw [norm_smul,Real.norm_of_nonneg hL]
  apply le_trans _ hn.le
  apply coeff_norm_le_of_pointwise_le
  intro j
  have hi : |(j i : ℝ)| ≤ ‖B.symm.toContinuousLinearMap‖ * ‖freq B j‖ := by
    have hl := (PiLp.norm_apply_le (B.symm (freq B j)) i).trans
      (B.symm.toContinuousLinearMap.le_opNorm (freq B j))
    simp only [freq,ContinuousLinearEquiv.symm_apply_apply] at hl
    exact hl
  have hw : w j = (‖freq B j‖:ℂ) * (u : Modes d) j := rfl
  rw [lp.coeFn_sub,Pi.sub_apply,translateWave_apply,char_axis,← sub_one_mul,norm_mul,lp.coeFn_smul,Pi.smul_apply,norm_smul,
    Real.norm_of_nonneg hL,hw,norm_mul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  refine (mul_le_mul_of_nonneg_right (phase_bound _ _) (norm_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2 * Real.pi)) (abs_nonneg s)) (norm_nonneg _)).trans_eq ?_
  unfold L waveFactor
  ring

end BlochApprox.ND
