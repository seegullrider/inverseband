import BlochApprox.CellConvolution
import BlochApprox.PlanarLattice
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! The Gaussian in physical real-space coordinates, wrapped onto the primitive cell. -/

open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

noncomputable section

namespace BlochApprox.Harmonics

local instance instRealSpaceGaussianPositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instRealSpaceGaussianLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

def fractionToCell (t : Momentum) : Cell := ((t 0 : UnitCircle), (t 1 : UnitCircle))

theorem fractionToCell_continuous : Continuous fractionToCell := by
  have h (i : Fin 2) : Continuous (fun x : Momentum => x i) :=
    (continuous_apply i).comp (PiLp.continuous_equiv 2 (fun _ : Fin 2 => ℝ))
  exact (continuous_quotient_mk'.comp (h 0)).prodMk (continuous_quotient_mk'.comp (h 1))

def fractionalCoordinates (B : Momentum ≃L[ℝ] Momentum) : Momentum →L[ℝ] Momentum :=
  (2 * Real.pi)⁻¹ • B.toContinuousLinearMap.adjoint

def cellProjection (B : Momentum ≃L[ℝ] Momentum) (x : Momentum) : Cell :=
  fractionToCell (fractionalCoordinates B x)

theorem cellProjection_continuous (B : Momentum ≃L[ℝ] Momentum) : Continuous (cellProjection B) :=
  fractionToCell_continuous.comp (fractionalCoordinates B).continuous

theorem gaussianWeight_even (B : Momentum ≃L[ℝ] Momentum) (β : ℝ) (m : ℤ × ℤ) :
    gaussianWeight B β (-m) = gaussianWeight B β m := by
  have h : reciprocalVector B ![(-m).1, (-m).2] = -reciprocalVector B ![m.1, m.2] := by
    unfold reciprocalVector
    rw [← map_neg B]
    congr 1
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    ext j
    fin_cases j <;> simp
  change Real.exp (-β * ‖reciprocalVector B ![(-m).1, (-m).2]‖ ^ 2) = _
  rw [h, norm_neg]
  rfl

theorem cellCharacter_fraction (m : ℤ × ℤ) (t : Momentum) :
    cellCharacter m (fractionToCell t) =
      Complex.exp ((2 * Real.pi * ((m.1 : ℝ) * t 0 + (m.2 : ℝ) * t 1) : ℝ) * Complex.I) := by
  change fourier m.1 (t 0 : UnitCircle) * fourier m.2 (t 1 : UnitCircle) = _
  rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem cellCharacter_projection (B : Momentum ≃L[ℝ] Momentum) (m : ℤ × ℤ)
    (x : Momentum) :
    cellCharacter m (cellProjection B x) =
      Complex.exp (Complex.I * (⟪reciprocalVector B ![m.1, m.2], x⟫_ℝ : ℝ)) := by
  let w : Momentum := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun j => (![m.1, m.2] j : ℝ)
  have hinner (v : Momentum) : ⟪w, v⟫_ℝ = (m.1 : ℝ) * v 0 + (m.2 : ℝ) * v 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, w, mul_comm]
  have hscale : 2 * Real.pi ≠ 0 := by positivity
  rw [cellProjection, cellCharacter_fraction, ← hinner]
  change Complex.exp ((2 * Real.pi * ⟪w, (2 * Real.pi)⁻¹ •
      B.toContinuousLinearMap.adjoint x⟫_ℝ : ℝ) * Complex.I) =
    Complex.exp (Complex.I * (⟪B w, x⟫_ℝ : ℝ))
  rw [real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right, ← mul_assoc,
    mul_inv_cancel₀ hscale, one_mul]
  congr 1
  exact mul_comm _ _

def gaussianRate (β : ℝ) : ℝ := (4 * β)⁻¹

/-- Isotropic probability density with physical variance σ² = 2β in each direction. -/
def gaussianDensity (β : ℝ) (x : Momentum) : ℝ :=
  gaussianRate β / Real.pi * Real.exp (-gaussianRate β * ‖x‖ ^ 2)

theorem gaussianDensity_nonneg {β : ℝ} (hβ : 0 < β) (x : Momentum) :
    0 ≤ gaussianDensity β x := by
  unfold gaussianDensity gaussianRate
  positivity

theorem gaussianDensity_neg (β : ℝ) (x : Momentum) :
    gaussianDensity β (-x) = gaussianDensity β x := by simp [gaussianDensity]

theorem gaussianDensity_continuous (β : ℝ) : Continuous (gaussianDensity β) := by
  unfold gaussianDensity
  fun_prop

theorem gaussianDensity_integrable {β : ℝ} (hβ : 0 < β) :
    Integrable (gaussianDensity β) := by
  have hr : 0 < gaussianRate β := by unfold gaussianRate; positivity
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (gaussianRate β : ℂ)) (by simpa using hr) 0 (0 : Momentum)).norm
  have he (x : Momentum) :
      ‖Complex.exp (-(gaussianRate β : ℂ) * (‖x‖ : ℂ) ^ 2 +
        0 * (⟪(0 : Momentum), x⟫_ℝ : ℝ))‖ = Real.exp (-gaussianRate β * ‖x‖ ^ 2) := by
    rw [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  simp_rw [he] at h
  exact h.const_mul _

theorem gaussianDensity_integral {β : ℝ} (hβ : 0 < β) :
    ∫ x, gaussianDensity β x = 1 := by
  have hr : 0 < gaussianRate β := by unfold gaussianRate; positivity
  unfold gaussianDensity
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hr]
  norm_num [Momentum, finrank_euclideanSpace]
  field_simp [hr.ne', Real.pi_ne_zero]

def gaussianVolume (β : ℝ) : Measure Momentum :=
  volume.withDensity (fun x => ENNReal.ofReal (gaussianDensity β x))

def wrappedGaussian (B : Momentum ≃L[ℝ] Momentum) (β : ℝ) : Measure Cell :=
  (gaussianVolume β).map (cellProjection B)

theorem gaussianVolume_probability {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (gaussianVolume β) := by
  constructor
  rw [gaussianVolume, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (gaussianDensity_integrable hβ)
      (Eventually.of_forall (gaussianDensity_nonneg hβ)), gaussianDensity_integral hβ]
  exact ENNReal.ofReal_one

theorem wrappedGaussian_probability (B : Momentum ≃L[ℝ] Momentum) {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (wrappedGaussian B β) := by
  letI := gaussianVolume_probability hβ
  constructor
  rw [wrappedGaussian, Measure.map_apply (cellProjection_continuous B).measurable
    MeasurableSet.univ, preimage_univ, measure_univ]

theorem integral_wrappedGaussian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Momentum ≃L[ℝ] Momentum) {β : ℝ} (hβ : 0 < β) {f : Cell → E}
    (hf : StronglyMeasurable f) :
    ∫ y, f y ∂wrappedGaussian B β =
      ∫ x, gaussianDensity β x • f (cellProjection B x) := by
  rw [wrappedGaussian, integral_map (cellProjection_continuous B).measurable.aemeasurable
    hf.aestronglyMeasurable, gaussianVolume,
    integral_withDensity_eq_integral_toReal_smul
      ((gaussianDensity_continuous β).measurable.ennreal_ofReal) (Eventually.of_forall fun _ =>
        ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (gaussianDensity_nonneg hβ _)]

theorem gaussianDensity_moment {β : ℝ} (hβ : 0 < β) (G : Momentum) :
    (∫ x, (gaussianDensity β x : ℂ) * Complex.exp (Complex.I * (⟪G, x⟫_ℝ : ℝ))) =
      (Real.exp (-β * ‖G‖ ^ 2) : ℂ) := by
  have hr : 0 < gaussianRate β := by unfold gaussianRate; positivity
  have hb : (gaussianRate β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (b := (gaussianRate β : ℂ)) (by simpa using hr) Complex.I G
  have hdim : (Module.finrank ℝ Momentum : ℂ) / 2 = 1 := by norm_num [Momentum]
  rw [hdim, Complex.cpow_one, Complex.I_sq, neg_one_mul] at h
  have he (x : Momentum) : (gaussianDensity β x : ℂ) *
      Complex.exp (Complex.I * (⟪G, x⟫_ℝ : ℝ)) =
      (gaussianRate β : ℂ) / Real.pi * Complex.exp
        (-(gaussianRate β : ℂ) * (‖x‖ : ℂ) ^ 2 + Complex.I * (⟪G, x⟫_ℝ : ℝ)) := by
    simp only [gaussianDensity, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_pow, Complex.exp_add]
    ring
  simp_rw [he]
  rw [integral_const_mul, h]
  have harg : -((‖G‖ : ℂ) ^ 2) / (4 * (gaussianRate β : ℂ)) =
      ((-β * ‖G‖ ^ 2 : ℝ) : ℂ) := by
    simp only [gaussianRate, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_inv, Complex.ofReal_ofNat]
    field_simp
    ring
  rw [harg, ← Complex.ofReal_exp, ← mul_assoc]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (gaussianRate β : ℂ) / Real.pi * ((Real.pi : ℂ) / gaussianRate β) = 1 from by
    field_simp, one_mul]

theorem wrappedGaussian_moment (B : Momentum ≃L[ℝ] Momentum) {β : ℝ} (hβ : 0 < β)
    (m : ℤ × ℤ) :
    ∫ y, cellCharacter m y ∂wrappedGaussian B β = (gaussianWeight B β m : ℂ) := by
  rw [integral_wrappedGaussian B hβ (cellCharacter_continuous m).stronglyMeasurable]
  simp_rw [cellCharacter_projection, Complex.real_smul]
  exact gaussianDensity_moment hβ (reciprocalVector B ![m.1, m.2])

def gaussianRealSpacePotential (B : Momentum ≃L[ℝ] Momentum) (β : ℝ)
    (U : Cell → ℝ) (x : Cell) : ℝ :=
  ∫ y, gaussianDensity β y * U (x + cellProjection B y)

theorem gaussianRealSpace_eq_average (B : Momentum ≃L[ℝ] Momentum) {β : ℝ}
    (hβ : 0 < β) (U : Cell → ℝ) (hU : Measurable U) (x : Cell) :
    gaussianRealSpacePotential B β U x = cellAverage (wrappedGaussian B β) U x := by
  symm
  unfold cellAverage
  exact integral_wrappedGaussian B hβ (hU.comp (measurable_const.add measurable_id)).stronglyMeasurable

theorem gaussianRealSpace_measurable (B : Momentum ≃L[ℝ] Momentum) {β : ℝ}
    (hβ : 0 < β) (U : Cell → ℝ) (hU : Measurable U) :
    Measurable (gaussianRealSpacePotential B β U) := by
  rw [funext (gaussianRealSpace_eq_average B hβ U hU)]
  letI := wrappedGaussian_probability B hβ
  exact cellAverage_measurable _ U hU

theorem gaussianRealSpace_bound (B : Momentum ≃L[ℝ] Momentum) {β : ℝ}
    (hβ : 0 < β) (U : Cell → ℝ) (hU : Measurable U) {M : ℝ}
    (hcap : ∀ x, ‖U x‖ ≤ M) (x : Cell) :
    ‖gaussianRealSpacePotential B β U x‖ ≤ M := by
  rw [gaussianRealSpace_eq_average B hβ U hU]
  letI := wrappedGaussian_probability B hβ
  exact cellAverage_bound _ U hcap x

theorem gaussianRealSpace_effectiveDual (B : Momentum ≃L[ℝ] Momentum) {β : ℝ}
    (hβ : 0 < β) (U : Cell → ℝ) (hU : Measurable U) {M : ℝ}
    (hcap : ∀ x, ‖U x‖ ≤ M) :
    boundedSourceWeakDual cellMeasure (gaussianRealSpacePotential B β U)
      (gaussianRealSpace_measurable B hβ U hU) (gaussianRealSpace_bound B hβ U hU hcap) =
      effectiveDual (gaussianWeight B β) (boundedSourceWeakDual cellMeasure U hU hcap) := by
  letI := wrappedGaussian_probability B hβ
  have h := cellAverage_effectiveDual (wrappedGaussian B β) (gaussianWeight B β)
    (fun _ => (Real.exp_pos _).le) (gaussianWeight_summable B hβ)
    (gaussianWeight_even B β) (wrappedGaussian_moment B hβ) U hU hcap
  rw [← h]
  apply WeakDual.toNormedDual.injective
  ext d
  change (∫ x, gaussianRealSpacePotential B β U x * d x ∂cellMeasure) =
    ∫ x, cellAverage (wrappedGaussian B β) U x * d x ∂cellMeasure
  simp only [gaussianRealSpace_eq_average B hβ U hU]

end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.gaussianDensity_integral
#print axioms BlochApprox.Harmonics.wrappedGaussian_moment
#print axioms BlochApprox.Harmonics.gaussianRealSpace_effectiveDual
