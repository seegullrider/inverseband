import BlochApprox.CutoffAxis
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory Set Filter
open scoped ENNReal ComplexConjugate BigOperators

noncomputable section

namespace BlochApprox.Harmonics.Bernstein

local instance instCutoffPolynomialPositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instCutoffPolynomialLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Signed frequencies inside the prescribed square. -/
def box (p : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(p:ℤ),-(p:ℤ)) ((p:ℤ),(p:ℤ))

theorem mem_box {p : ℕ} {m : ℤ × ℤ} :
    m ∈ box p ↔ m.1.natAbs ≤ p ∧ m.2.natAbs ≤ p := by
  rw [box, Finset.mem_Icc]
  change ((-(p:ℤ) ≤ m.1 ∧ -(p:ℤ) ≤ m.2) ∧ (m.1 ≤ p ∧ m.2 ≤ p)) ↔ _
  omega

theorem freq_mem {p : ℕ} {m : ℤ × ℤ} (hm : m ∈ box p) (i : Bool) :
    (freq i m).natAbs ≤ p := by
  cases i
  · exact (mem_box.mp hm).1
  · exact (mem_box.mp hm).2

def poly (p : ℕ) (a : ℤ × ℤ → ℂ) : C(Cell, ℂ) :=
  ⟨fun x => ∑ m ∈ box p, a m * cellCharacter m x,
   continuous_finset_sum _ fun m _ => continuous_const.mul (cellCharacter_continuous m)⟩

theorem poly_apply (p : ℕ) (a : ℤ × ℤ → ℂ) (x : Cell) :
    poly p a x = ∑ m ∈ box p, a m * cellCharacter m x := rfl

private theorem orth (m n : ℤ × ℤ) :
    (∫ x, cellCharacter (-m) x * cellCharacter n x ∂cellMeasure) =
      if m = n then (1 : ℂ) else 0 := by
  have h (i j : ℤ) : (∫ x, fourier (-i) x * fourier j x ∂circleMeasure) =
      if i = j then (1 : ℂ) else 0 := by
    have horth := orthonormal_iff_ite.1 (orthonormal_fourier (T := (1 : ℝ))) i j
    rw [ContinuousMap.inner_toLp] at horth
    simp_rw [← fourier_neg] at horth
    simpa only [mul_comm (fourier (-i) _)] using horth
  simp only [cellCharacter, Prod.fst_neg, Prod.snd_neg]
  simp_rw [mul_mul_mul_comm (fourier (-m.1) _) (fourier (-m.2) _)
    (fourier n.1 _) (fourier n.2 _)]
  rw [integral_prod_mul (fun x : UnitCircle => fourier (-m.1) x * fourier n.1 x)
    (fun x : UnitCircle => fourier (-m.2) x * fourier n.2 x), h, h]
  by_cases h₁ : m.1 = n.1 <;> by_cases h₂ : m.2 = n.2 <;>
    simp [Prod.ext_iff, h₁, h₂]

theorem coeff_poly (p : ℕ) (a : ℤ × ℤ → ℂ) (k : ℤ × ℤ) :
    (∫ x, cellCharacter (-k) x * poly p a x ∂cellMeasure) =
      if k ∈ box p then a k else 0 := by
  simp_rw [poly_apply, Finset.mul_sum, mul_left_comm (cellCharacter (-k) _) (a _)]
  rw [integral_finset_sum]
  · simp only [integral_const_mul, orth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  · exact fun _ _ => (continuous_const.mul ((cellCharacter_continuous _).mul
      (cellCharacter_continuous _))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

theorem poly_ae {M : ℝ} {p : ℕ} (U : BoundedCellSource M) (hu : U ∈ boundedCutoff p) :
    (fun x => (U.value x : ℂ)) =ᵐ[cellMeasure] poly p (cellCoeff U.value) := by
  let V := poly p (cellCoeff U.value)
  have hw : asCellWaves U.value U.measurable_value U.cap =
      ContinuousMap.toLp 2 cellMeasure ℂ V := by
    apply cellFourierTransform.injective
    apply Subtype.ext
    funext m
    rw [cellFourier_asCellWaves, cellFourierTransform_apply]
    have hk : cellCoeff U.value (m 0, m 1) =
        (∫ x, cellCharacter (-(m 0, m 1)) x * V x ∂cellMeasure) := by
      rw [coeff_poly]
      split
      · rfl
      · rename_i h
        rw [mem_box] at h
        apply hu
        omega
    rw [hk]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) cellMeasure V] with x hx
    rw [hx]
  have hw' := asCellWaves_ae U.value U.measurable_value U.cap
  rw [hw] at hw'
  exact hw'.symm.trans (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) cellMeasure V)

theorem poly_cap {M : ℝ} {p : ℕ} (U : BoundedCellSource M) (hu : U ∈ boundedCutoff p) (x : Cell) :
    ‖poly p (cellCoeff U.value) x‖ ≤ M := by
  let V := poly p (cellCoeff U.value)
  have he : (fun y => min ‖V y‖ M) =ᵐ[cellMeasure] fun y => ‖V y‖ := by
    filter_upwards [poly_ae U hu] with y hy
    apply min_eq_left
    change (U.value y : ℂ) = V y at hy
    rw [← hy, Complex.norm_real]
    exact U.cap y
  have h := Measure.eq_of_ae_eq he (V.continuous.norm.min continuous_const) V.continuous.norm
  exact min_eq_left_iff.mp (congrFun h x)

end BlochApprox.Harmonics.Bernstein

#print axioms BlochApprox.Harmonics.Bernstein.poly_ae
#print axioms BlochApprox.Harmonics.Bernstein.poly_cap
