import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Prod

/-! Normalization and amplitude control for the Fejér source average. -/

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

noncomputable section

namespace BlochApprox.Harmonics

local instance instFejerKernelPositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instFejerKernelLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev UnitCircle := AddCircle (1 : ℝ)

abbrev circleMeasure : Measure UnitCircle := AddCircle.haarAddCircle

def fourierSum (p : ℕ) : C(UnitCircle, ℂ) :=
  ∑ j ∈ Finset.range (p + 1), fourier (j : ℤ)

def fejerKernel1 (p : ℕ) (x : UnitCircle) : ℝ :=
  ‖fourierSum p x‖ ^ 2 / ((p : ℝ) + 1)

theorem fejerKernel1_nonneg (p : ℕ) (x : UnitCircle) : 0 ≤ fejerKernel1 p x := by
  unfold fejerKernel1
  positivity

theorem fejerKernel1_continuous (p : ℕ) : Continuous (fejerKernel1 p) :=
  (((fourierSum p).continuous.norm).pow 2).div_const _

theorem fejerKernel1_even (p : ℕ) (x : UnitCircle) : fejerKernel1 p (-x) = fejerKernel1 p x := by
  have hf (j : ℕ) : fourier (j : ℤ) (-x) = conj (fourier (j : ℤ) x) := by
    rw [← fourier_neg, fourier_apply, fourier_apply, zsmul_neg, neg_zsmul]
  have hsum : fourierSum p (-x) = conj (fourierSum p x) := by
    simp only [fourierSum, ContinuousMap.sum_apply, _root_.map_sum, hf]
  simp only [fejerKernel1, hsum, Complex.norm_conj]

theorem fejerKernel1_integral (p : ℕ) :
    ∫ x, fejerKernel1 p x ∂circleMeasure = 1 := by
  let A := (ContinuousMap.toLp 2 circleMeasure ℂ : C(UnitCircle, ℂ) →L[ℂ] Lp ℂ 2 circleMeasure)
  have ho : Orthonormal ℂ (fun j : ℕ => fourierLp 2 (j : ℤ) :
      ℕ → Lp ℂ 2 circleMeasure) :=
    orthonormal_fourier.comp (fun j : ℕ => (j : ℤ)) (by
      intro i j hij
      change (i : ℤ) = (j : ℤ) at hij
      exact_mod_cast hij)
  have hinner : ⟪A (fourierSum p), A (fourierSum p)⟫_ℂ = (p : ℂ) + 1 := by
    simpa [A, fourierSum, _root_.map_sum, Finset.sum_const, nsmul_eq_mul] using
      ho.inner_sum (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) (Finset.range (p + 1))
  have hfun : Continuous (fun x => fourierSum p x * conj (fourierSum p x)) :=
    (fourierSum p).continuous.mul (Complex.continuous_conj.comp (fourierSum p).continuous)
  have hnorm : ∫ x, ‖fourierSum p x‖ ^ 2 ∂circleMeasure = (p : ℝ) + 1 := by
    rw [show (fun x => ‖fourierSum p x‖ ^ 2) =
        (fun x => (fourierSum p x * conj (fourierSum p x)).re) from
      funext fun x => by rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]]
    have h := congrArg Complex.re hinner
    simp only [A, ContinuousMap.inner_toLp] at h
    have hre := integral_re (hfun.integrable_of_hasCompactSupport (μ := circleMeasure)
      (HasCompactSupport.of_compactSpace _))
    change (∫ x, (fourierSum p x * conj (fourierSum p x)).re ∂circleMeasure) =
      (∫ x, fourierSum p x * conj (fourierSum p x) ∂circleMeasure).re at hre
    rw [hre]
    simpa only [Complex.add_re, Complex.natCast_re, Complex.one_re] using h
  unfold fejerKernel1
  rw [integral_div, hnorm, div_self (by positivity)]

abbrev Cell := UnitCircle × UnitCircle

abbrev cellMeasure : Measure Cell := circleMeasure.prod circleMeasure

def fejerKernel2 (p : ℕ) (x : Cell) : ℝ := fejerKernel1 p x.1 * fejerKernel1 p x.2

theorem fejerKernel2_nonneg (p : ℕ) (x : Cell) : 0 ≤ fejerKernel2 p x :=
  mul_nonneg (fejerKernel1_nonneg p x.1) (fejerKernel1_nonneg p x.2)

theorem fejerKernel2_integral (p : ℕ) : ∫ x, fejerKernel2 p x ∂cellMeasure = 1 := by
  unfold fejerKernel2
  rw [integral_prod_mul, fejerKernel1_integral, mul_one]

theorem fejerKernel2_continuous (p : ℕ) : Continuous (fejerKernel2 p) :=
  ((fejerKernel1_continuous p).comp continuous_fst).mul
    ((fejerKernel1_continuous p).comp continuous_snd)

theorem fejerKernel2_even (p : ℕ) (x : Cell) : fejerKernel2 p (-x) = fejerKernel2 p x := by
  exact congrArg₂ (· * ·) (fejerKernel1_even p x.1) (fejerKernel1_even p x.2)

/-- Convolution with a nonnegative probability kernel preserves the source's
amplitude bound wherever the translated source satisfies that bound a.e. -/
theorem probability_average_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (K f : X → ℝ) (M : ℝ) (hK : Integrable K μ)
    (hpos : ∀ᵐ y ∂μ, 0 ≤ K y) (hmass : ∫ y, K y ∂μ = 1)
    (hf : ∀ᵐ y ∂μ, ‖f y‖ ≤ M) (hint : Integrable (fun y => K y * f y) μ) :
    ‖∫ y, K y * f y ∂μ‖ ≤ M := by
  calc
    _ ≤ ∫ y, ‖K y * f y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, K y * M ∂μ := by
      apply integral_mono_ae hint.norm (hK.mul_const M)
      filter_upwards [hpos, hf] with y hy hfy
      rw [norm_mul, Real.norm_of_nonneg hy]
      exact mul_le_mul_of_nonneg_left hfy hy
    _ = M := by rw [integral_mul_const, hmass, one_mul]

/-- The product Fejér average satisfies the source height bound at each point
of the two-dimensional cell. The even kernel is used in the plus-shift
convention. -/
theorem fejer_average_bound (p : ℕ) (U : Cell → ℝ) (M : ℝ)
    (hU : AEStronglyMeasurable U cellMeasure) (hM : ∀ᵐ y ∂cellMeasure, ‖U y‖ ≤ M)
    (x : Cell) : ‖∫ y, fejerKernel2 p y * U (x + y) ∂cellMeasure‖ ≤ M := by
  have ht : MeasurePreserving (fun y : Cell => x + y) cellMeasure cellMeasure :=
    (measurePreserving_add_left circleMeasure x.1).prod
      (measurePreserving_add_left circleMeasure x.2)
  have hu : ∀ᵐ y ∂cellMeasure, ‖U (x + y)‖ ≤ M := ht.quasiMeasurePreserving.ae hM
  have hk := (fejerKernel2_continuous p).integrable_of_hasCompactSupport (μ := cellMeasure)
    (HasCompactSupport.of_compactSpace _)
  apply probability_average_bound _ _ _ hk (Filter.Eventually.of_forall (fejerKernel2_nonneg p))
    (fejerKernel2_integral p) hu
  apply (hk.mul_const M).mono'
    (hk.aestronglyMeasurable.mul (hU.comp_quasiMeasurePreserving ht.quasiMeasurePreserving))
  filter_upwards [hu] with y hy
  change ‖fejerKernel2 p y * U (x + y)‖ ≤ fejerKernel2 p y * M
  rw [norm_mul, Real.norm_of_nonneg (fejerKernel2_nonneg p y)]
  exact mul_le_mul_of_nonneg_left hy (fejerKernel2_nonneg p y)

end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.fejerKernel2_integral
#print axioms BlochApprox.Harmonics.probability_average_bound
#print axioms BlochApprox.Harmonics.fejer_average_bound
