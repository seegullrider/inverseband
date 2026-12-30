import BlochApprox.FejerMultipliers
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Positive trigonometric kernels from the first Dirichlet eigenvector of a path.
We divide by the actual squared norm, avoiding any normalization convention. -/

open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section

namespace BlochApprox.Harmonics

local instance instSineKernelPositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instSineKernelLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

namespace SineKernel

def angle (p : ℕ) : ℝ := Real.pi / ((p : ℝ) + 2)

def box (p : ℕ) := Finset.Icc (0 : ℤ) (p : ℤ)

def b (p : ℕ) (j : ℤ) : ℝ :=
  if j ∈ box p then Real.sin (((j : ℝ) + 1) * angle p) else 0

def mass (p : ℕ) := ∑ j ∈ box p, b p j * b p j

def weight (p : ℕ) (n : ℤ) : ℝ :=
  (∑ j ∈ box p, b p j * b p (j + n)) / mass p

theorem b_pos (p : ℕ) {j : ℤ} (hj : j ∈ box p) : 0 < b p j := by
  rw [b, if_pos hj]
  rw [box, Finset.mem_Icc] at hj
  have h0 : (0 : ℝ) ≤ j := by exact_mod_cast hj.1
  have h1 : (j : ℝ) ≤ p := by exact_mod_cast hj.2
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold angle
    positivity
  · rw [angle, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]

theorem b_nonneg (p : ℕ) (j : ℤ) : 0 ≤ b p j := by
  by_cases h : j ∈ box p
  · exact (b_pos p h).le
  · simp [b, h]

theorem mass_pos (p : ℕ) : 0 < mass p := by
  have hz : (0 : ℤ) ∈ box p := by simp [box]
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨0, hz, mul_pos (b_pos p hz) (b_pos p hz)⟩

theorem weight_nonneg (p : ℕ) (n : ℤ) : 0 ≤ weight p n :=
  div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (b_nonneg p _) (b_nonneg p _))
    (mass_pos p).le

theorem weight_zero (p : ℕ) : weight p 0 = 1 := by
  simp only [weight, add_zero]
  exact div_self (mass_pos p).ne'

theorem outside {p : ℕ} {n : ℤ} (hn : p < n.natAbs) : weight p n = 0 := by
  unfold weight
  rw [Finset.sum_eq_zero, zero_div]
  intro j hj
  have h : j + n ∉ box p := by
    simp only [box, Finset.mem_Icc] at *
    omega
  rw [show b p (j + n) = 0 from if_neg h, mul_zero]

private theorem padded (p : ℕ) (j : ℤ) (hj : -1 ≤ j) (hk : j ≤ (p : ℤ) + 1) :
    b p j = Real.sin (((j : ℝ) + 1) * angle p) := by
  unfold b
  split
  · rfl
  · rename_i h
    rw [box, Finset.mem_Icc] at h
    rcases show j = -1 ∨ j = (p : ℤ) + 1 by omega with rfl | rfl
    · simp
    · push_cast
      rw [show (p : ℝ) + 1 + 1 = p + 2 by ring, angle,
        mul_div_cancel₀ _ (by positivity), Real.sin_pi]

theorem recurrence (p : ℕ) {j : ℤ} (hj : j ∈ box p) :
    b p (j + 1) + b p (j + -1) = 2 * Real.cos (angle p) * b p j := by
  rw [box, Finset.mem_Icc] at hj
  rw [padded p (j + 1) (by omega) (by omega), padded p (j + -1) (by omega) (by omega),
    padded p j (by omega) (by omega)]
  push_cast
  rw [show ((j : ℝ) + 1 + 1) * angle p = ((j : ℝ) + 1) * angle p + angle p by ring,
    show ((j : ℝ) + -1 + 1) * angle p = ((j : ℝ) + 1) * angle p - angle p by ring,
    Real.sin_add, Real.sin_sub]
  ring

private def wave (p : ℕ) (n : ℤ) : C(UnitCircle, ℂ) :=
  ∑ j ∈ box p, (b p j : ℂ) • fourier (j + n)

def density (p : ℕ) (x : UnitCircle) : ℝ := ‖wave p 0 x‖ ^ 2 / mass p

theorem continuous_density (p : ℕ) : Continuous (density p) :=
  (((wave p 0).continuous.norm).pow 2).div_const _

theorem density_nonneg (p : ℕ) (x : UnitCircle) : 0 ≤ density p x :=
  div_nonneg (sq_nonneg _) (mass_pos p).le

theorem moment (p : ℕ) (n : ℤ) :
    ∫ x, fourier (-n) x * (density p x : ℂ) ∂circleMeasure = (weight p n : ℂ) := by
  let A := (ContinuousMap.toLp 2 circleMeasure ℂ : C(UnitCircle, ℂ) →L[ℂ] Lp ℂ 2 circleMeasure)
  have hi : ⟪A (wave p n), A (wave p 0)⟫_ℂ =
      ((∑ j ∈ box p, b p j * b p (j + n) : ℝ) : ℂ) := by
    have ho (i j : ℤ) : ⟪A (fourier i), A (fourier j)⟫_ℂ =
        if i = j then (1 : ℂ) else 0 :=
      orthonormal_iff_ite.1 (orthonormal_fourier (T := (1 : ℝ))) i j
    simp only [wave, map_sum, map_smul, add_zero]
    rw [sum_inner]
    simp only [inner_sum, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, ho, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    by_cases h : j + n ∈ box p
    · simp [h, mul_comm]
    · simp [h, show b p (j + n) = 0 from if_neg h]
  have step (x : UnitCircle) : wave p n x = wave p 0 x * fourier n x := by
    simp only [wave, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
      add_zero, fourier_add, Finset.sum_mul, mul_assoc]
  simp only [density, weight, Complex.ofReal_div]
  simp_rw [← mul_div_assoc]
  rw [integral_div, ← hi]
  simp only [A, ContinuousMap.inner_toLp]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change fourier (-n) x * ((‖wave p 0 x‖ ^ 2 : ℝ) : ℂ) =
      wave p 0 x * conj (wave p n x)
    rw [step, map_mul, ← fourier_neg, Complex.sq_norm, ← Complex.mul_conj]
    ring

theorem realMoment (p : ℕ) (n : ℤ) :
    ∫ x, (fourier n x).re * density p x ∂circleMeasure = weight p n := by
  have hc := ((fourier (-n) : C(UnitCircle, ℂ)).continuous.mul
    (Complex.continuous_ofReal.comp (continuous_density p)))
  have h := integral_re (hc.integrable_of_hasCompactSupport (μ := circleMeasure)
    (HasCompactSupport.of_compactSpace _))
  change (∫ x, (fourier (-n) x * (density p x : ℂ)).re ∂circleMeasure) =
    (∫ x, fourier (-n) x * (density p x : ℂ) ∂circleMeasure).re at h
  rw [moment] at h
  simpa only [fourier_neg, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.ofReal_re, Complex.conj_re] using h

theorem normalized (p : ℕ) : ∫ x, density p x ∂circleMeasure = 1 := by
  simpa only [fourier_zero, Complex.one_re, one_mul, weight_zero] using realMoment p 0

theorem even_weight (p : ℕ) (n : ℤ) : weight p (-n) = weight p n := by
  rw [← realMoment, ← realMoment p n]
  simp only [fourier_neg, Complex.conj_re]

theorem first (p : ℕ) : weight p 1 = Real.cos (angle p) := by
  have h : weight p 1 + weight p (-1) = 2 * Real.cos (angle p) := by
    rw [weight, weight, ← add_div, div_eq_iff (mass_pos p).ne', ← Finset.sum_add_distrib,
      mass, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← mul_add, recurrence p hj]
    ring
  rw [even_weight] at h
  linarith

end SineKernel

theorem chord_sq {z : ℂ} (hz : ‖z‖ = 1) : ‖z - 1‖ ^ 2 = 2 * (1 - z.re) := by
  have h := congrArg (fun t : ℝ => t ^ 2) hz
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_im, Complex.one_re] at h ⊢
  linarith

theorem fourier_chord_nat (x : UnitCircle) (n : ℕ) :
    ‖fourier (n : ℤ) x - 1‖ ≤ (n : ℝ) * ‖fourier 1 x - 1‖ := by
  induction n with
  | zero => simp [fourier_zero]
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ, fourier_add, add_mul, one_mul]
    calc
      _ = ‖(fourier (n : ℤ) x - 1) * fourier 1 x + (fourier 1 x - 1)‖ := by congr 1; ring
      _ ≤ _ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, show ‖fourier 1 x‖ = 1 from Circle.norm_coe _, mul_one]
        exact add_le_add_right ih _

theorem fourier_re_defect (x : UnitCircle) (n : ℕ) :
    1 - (fourier (n : ℤ) x).re ≤ (n : ℝ) ^ 2 * (1 - (fourier 1 x).re) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (fourier_chord_nat x n) 2
  rw [chord_sq (z := fourier (n : ℤ) x) (Circle.norm_coe _), mul_pow,
    chord_sq (z := fourier 1 x) (Circle.norm_coe _)] at h
  linarith

namespace SineKernel

theorem defect_integral (p : ℕ) (n : ℤ) :
    ∫ x, (1 - (fourier n x).re) * density p x ∂circleMeasure = 1 - weight p n := by
  have hf : Continuous (fun x : UnitCircle => (fourier n x).re * density p x) :=
    (Complex.continuous_re.comp (fourier n : C(UnitCircle, ℂ)).continuous).mul
    (continuous_density p)
  simp_rw [sub_mul, one_mul]
  rw [integral_sub ((continuous_density p).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    normalized, realMoment]

theorem weight_le_one (p : ℕ) (n : ℤ) : weight p n ≤ 1 := by
  apply sub_nonneg.mp
  rw [← defect_integral]
  exact integral_nonneg fun x => mul_nonneg
    (sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (Circle.norm_coe _))) (density_nonneg p x)

theorem defect_nat (p n : ℕ) :
    1 - weight p n ≤ (n : ℝ) ^ 2 * (1 - weight p 1) := by
  have hi (j : ℤ) : Integrable (fun x => (1 - (fourier j x).re) * density p x) circleMeasure :=
    ((continuous_const.sub (Complex.continuous_re.comp (fourier j : C(UnitCircle, ℂ)).continuous)).mul
      (continuous_density p)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← defect_integral, ← defect_integral, ← integral_const_mul]
  apply integral_mono (hi _) ((hi 1).const_mul _)
  intro x
  simp only [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (fourier_re_defect x n) (density_nonneg p x)

def factor (p : ℕ) := Real.pi ^ 2 / (2 * ((p : ℝ) + 2) ^ 2)

theorem defect (p : ℕ) (n : ℤ) : 1 - weight p n ≤ factor p * (n : ℝ) ^ 2 := by
  have h := defect_nat p n.natAbs
  rw [first, Int.natCast_natAbs, Int.cast_natAbs, Int.cast_abs, sq_abs] at h
  have he : weight p |n| = weight p n := by
    rcases le_total 0 n with hn | hn
    · rw [abs_of_nonneg hn]
    · rw [abs_of_nonpos hn, even_weight]
  rw [he] at h
  have hc : 1 - Real.cos (angle p) ≤ factor p := by
    rw [show factor p = angle p ^ 2 / 2 by unfold factor angle; rw [div_pow]; field_simp; ring]
    linarith [Real.one_sub_sq_div_two_le_cos (x := angle p)]
  exact h.trans ((mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans_eq (mul_comm _ _))

def multiplier (p : ℕ) (m : ℤ × ℤ) : ℝ := weight p m.1 * weight p m.2

theorem multiplier_mem (p : ℕ) (m : ℤ × ℤ) : multiplier p m ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _),
    (mul_le_of_le_one_right (weight_nonneg _ _) (weight_le_one _ _)).trans (weight_le_one _ _)⟩

theorem multiplier_outside {p : ℕ} {m : ℤ × ℤ} (h : p < m.1.natAbs ∨ p < m.2.natAbs) :
    multiplier p m = 0 := by
  rcases h with h | h <;> simp [multiplier, outside h]

def radiusSq (m : ℤ × ℤ) : ℝ := (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2

theorem multiplier_defect (p : ℕ) (m : ℤ × ℤ) :
    1 - multiplier p m ≤ factor p * radiusSq m := by
  unfold multiplier radiusSq
  rw [mul_add]
  nlinarith [defect p m.1, defect p m.2,
    mul_nonneg (sub_nonneg.mpr (weight_le_one p m.1)) (sub_nonneg.mpr (weight_le_one p m.2))]

/-- Every probability kernel with cutoff p loses at least this much at the
first mode. Only the vanishing moment at p + 1 is needed. -/
theorem positive_kernel_lower (p : ℕ) (ν : Measure UnitCircle) [IsProbabilityMeasure ν]
    (h : (∫ x, (fourier ((p + 1 : ℕ) : ℤ) x).re ∂ν) = 0) :
    1 ≤ ((p : ℝ) + 1)^2 * (1 - ∫ x, (fourier 1 x).re ∂ν) := by
  have hi (j : ℤ) : Integrable (fun x : UnitCircle => (fourier j x).re) ν :=
    (Complex.continuous_re.comp (fourier j : C(UnitCircle, ℂ)).continuous
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := integral_mono ((integrable_const (1 : ℝ)).sub (hi ((p + 1 : ℕ) : ℤ)))
    (((integrable_const (1 : ℝ)).sub (hi 1)).const_mul (((p+1 : ℕ) : ℝ)^2))
    (fun x => fourier_re_defect x (p+1))
  simp only [Pi.sub_apply, integral_const_mul, integral_sub (integrable_const _) (hi _), h,
    integral_const, measureReal_univ_eq_one, one_smul, sub_zero] at he
  push_cast at he
  exact he

end SineKernel
end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.SineKernel.moment
#print axioms BlochApprox.Harmonics.SineKernel.multiplier_defect
#print axioms BlochApprox.Harmonics.SineKernel.positive_kernel_lower
