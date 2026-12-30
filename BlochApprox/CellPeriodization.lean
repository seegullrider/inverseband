import BlochApprox.RealSpaceGaussian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Unfold the wrapped Gaussian into its real-space lattice sum. -/

open MeasureTheory Set Filter
open scoped ENNReal Pointwise

noncomputable section

namespace BlochApprox.Harmonics

local instance instCellPeriodizationPositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def fractionalBasis (B : Momentum ≃L[ℝ] Momentum) : Momentum ≃L[ℝ] Momentum :=
  ContinuousLinearEquiv.equivOfInverse' (fractionalCoordinates B)
    ((2 * Real.pi) • B.symm.toContinuousLinearMap.adjoint)
    (by
      have h : (2 * Real.pi) ≠ 0 := by positivity
      rw [fractionalCoordinates, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
        smul_smul, inv_mul_cancel₀ h, one_smul, ← ContinuousLinearMap.adjoint_comp,
        B.coe_symm_comp_coe, ContinuousLinearMap.adjoint_id])
    (by
      have h : (2 * Real.pi) ≠ 0 := by positivity
      rw [fractionalCoordinates, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
        smul_smul, mul_inv_cancel₀ h, one_smul, ← ContinuousLinearMap.adjoint_comp,
        B.coe_comp_coe_symm, ContinuousLinearMap.adjoint_id])

def directBasis (B : Momentum ≃L[ℝ] Momentum) : Momentum ≃L[ℝ] Momentum :=
  (fractionalBasis B).symm

def cellArea (B : Momentum ≃L[ℝ] Momentum) : ℝ :=
  |LinearMap.det (directBasis B).toLinearEquiv.toLinearMap|

def momentumPair : Momentum ≃ᵐ ℝ × ℝ :=
  (EuclideanSpace.measurableEquiv (Fin 2)).trans (MeasurableEquiv.finTwoArrow (α := ℝ))

theorem momentumPair_measurePreserving : MeasurePreserving momentumPair volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2))

private def pairCell (z : ℝ × ℝ) : Cell := ((z.1 : UnitCircle), (z.2 : UnitCircle))

private theorem pairCell_measurable : Measurable pairCell :=
  (AddCircle.measurable_mk'.comp measurable_fst).prodMk
    (AddCircle.measurable_mk'.comp measurable_snd)

private def fundamentalBox : Set (ℝ × ℝ) := Ioc 0 1 ×ˢ Ioc 0 1

private theorem fundamentalBox_measurable : MeasurableSet fundamentalBox :=
  measurableSet_Ioc.prod measurableSet_Ioc

private theorem pairCell_measurePreserving :
    MeasurePreserving pairCell (volume.restrict fundamentalBox) cellMeasure := by
  have hv : (volume : Measure UnitCircle) = circleMeasure := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp
  have h : MeasurePreserving ((↑) : ℝ → UnitCircle)
      (volume.restrict (Ioc 0 1)) circleMeasure := by
    simpa only [zero_add, hv] using AddCircle.measurePreserving_mk (1 : ℝ) 0
  have hp := h.prod h
  rw [Measure.prod_restrict] at hp
  exact hp

/-- The representative in the half-open fractional-coordinate square. -/
def cellRepresentative (x : Cell) : ℝ × ℝ :=
  ((AddCircle.measurableEquivIoc (1 : ℝ) 0 x.1).val,
   (AddCircle.measurableEquivIoc (1 : ℝ) 0 x.2).val)

theorem cellRepresentative_measurable : Measurable cellRepresentative :=
  (measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable.comp measurable_fst)).prodMk
    (measurable_subtype_coe.comp
      ((AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable.comp measurable_snd))

private theorem representative_pairCell {z : ℝ × ℝ} (hz : z ∈ fundamentalBox) :
    cellRepresentative (pairCell z) = z := by
  let e := AddCircle.measurableEquivIoc (1 : ℝ) 0
  have hx : z.1 ∈ Ioc (0 : ℝ) (0 + 1) := by simpa only [zero_add] using hz.1
  have hy : z.2 ∈ Ioc (0 : ℝ) (0 + 1) := by simpa only [zero_add] using hz.2
  exact Prod.ext (congrArg Subtype.val (e.apply_symm_apply ⟨z.1, hx⟩))
    (congrArg Subtype.val (e.apply_symm_apply ⟨z.2, hy⟩))

private def integerTranslation : ℤ × ℤ →+ ℝ × ℝ where
  toFun n := (n.1, n.2)
  map_zero' := by ext <;> simp
  map_add' := by intro a b; ext <;> simp

local instance instCellPeriodizationAddAction : AddAction (ℤ × ℤ) (ℝ × ℝ) := AddAction.compHom _ integerTranslation

private theorem integer_vadd (n : ℤ × ℤ) (z : ℝ × ℝ) :
    n +ᵥ z = ((n.1 : ℝ) + z.1, (n.2 : ℝ) + z.2) := rfl

local instance instCellPeriodizationMeasurableVAdd : MeasurableVAdd (ℤ × ℤ) (ℝ × ℝ) where
  measurable_const_vadd _ := measurable_const.add measurable_id
  measurable_vadd_const _ := measurable_of_countable _

local instance instCellPeriodizationVAddInvariantMeasure : VAddInvariantMeasure (ℤ × ℤ) (ℝ × ℝ) volume where
  measure_preimage_vadd n _ hs :=
    (measurePreserving_add_left volume (integerTranslation n)).measure_preimage hs.nullMeasurableSet

private theorem fundamentalBox_isFundamental :
    IsAddFundamentalDomain (ℤ × ℤ) fundamentalBox volume := by
  apply IsAddFundamentalDomain.mk' fundamentalBox_measurable.nullMeasurableSet
  intro z
  obtain ⟨i, hi, hui⟩ := existsUnique_add_zsmul_mem_Ioc zero_lt_one z.1 0
  obtain ⟨j, hj, huj⟩ := existsUnique_add_zsmul_mem_Ioc zero_lt_one z.2 0
  have hf (n : ℤ × ℤ) : n +ᵥ z ∈ fundamentalBox ↔
      z.1 + n.1 • (1 : ℝ) ∈ Ioc 0 (0 + 1) ∧ z.2 + n.2 • (1 : ℝ) ∈ Ioc 0 (0 + 1) := by
    rw [integer_vadd]
    simp [fundamentalBox, add_comm, zsmul_eq_mul]
  exact ⟨(i, j), (hf _).2 ⟨hi, hj⟩,
    fun n hn => Prod.ext (hui n.1 ((hf _).1 hn).1) (huj n.2 ((hf _).1 hn).2)⟩

private theorem pairCell_vadd (n : ℤ × ℤ) (z : ℝ × ℝ) : pairCell (n +ᵥ z) = pairCell z := by
  rw [integer_vadd]
  apply Prod.ext
  · change ((n.1 + z.1 : ℝ) : UnitCircle) = (z.1 : UnitCircle)
    simp [add_comm]
  · change ((n.2 + z.2 : ℝ) : UnitCircle) = (z.2 : UnitCircle)
    simp [add_comm]

private theorem lintegral_to_fractional (B : Momentum ≃L[ℝ] Momentum)
    (f : Momentum → ℝ≥0∞) :
    (∫⁻ x, f x) = ENNReal.ofReal (cellArea B) * ∫⁻ z : ℝ × ℝ,
      f (directBasis B (momentumPair.symm z)) := by
  let e := (fractionalBasis B).toHomeomorph.toMeasurableEquiv
  have hd : LinearMap.det (fractionalBasis B).toLinearEquiv.toLinearMap ≠ 0 :=
    (fractionalBasis B).toLinearEquiv.isUnit_det'.ne_zero
  have hm : (volume : Measure Momentum).map e = ENNReal.ofReal (cellArea B) • volume := by
    change (volume : Measure Momentum).map (fractionalBasis B).toLinearEquiv.toLinearMap = _
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd, cellArea, directBasis,
      ContinuousLinearEquiv.symm_toLinearEquiv, LinearEquiv.det_coe_symm]
  have hp := momentumPair_measurePreserving.lintegral_map_equiv
    (fun z => f (directBasis B (momentumPair.symm z))) momentumPair
  rw [hp]
  simp only [MeasurableEquiv.symm_apply_apply]
  change (∫⁻ x, f x) = ENNReal.ofReal (cellArea B) •
    ∫⁻ y, f (directBasis B y)
  rw [← lintegral_smul_measure, ← hm, lintegral_map_equiv _ e]
  congr with x
  exact congrArg f ((fractionalBasis B).symm_apply_apply x).symm

private def fractionalDensity (B : Momentum ≃L[ℝ] Momentum) (β : ℝ) (z : ℝ × ℝ) :
    ℝ≥0∞ :=
  ENNReal.ofReal (gaussianDensity β (directBasis B (momentumPair.symm z)))

/-- Gaussian density relative to normalized Haar measure. Its terms are the physical
Gaussian evaluated at all lattice translates, multiplied by the primitive-cell area. -/
def periodizedGaussian (B : Momentum ≃L[ℝ] Momentum) (β : ℝ) (x : Cell) : ℝ≥0∞ :=
  ENNReal.ofReal (cellArea B) *
    ∑' n : ℤ × ℤ, fractionalDensity B β (n +ᵥ cellRepresentative x)

theorem periodizedGaussian_measurable (B : Momentum ≃L[ℝ] Momentum) (β : ℝ) :
    Measurable (periodizedGaussian B β) := by
  apply Measurable.const_mul
  apply Measurable.ennreal_tsum
  intro n
  exact (((gaussianDensity_continuous β).measurable.comp (directBasis B).continuous.measurable).comp
    (momentumPair.symm.measurable.comp
      (measurable_const.add cellRepresentative_measurable))).ennreal_ofReal

theorem wrappedGaussian_eq_periodized (B : Momentum ≃L[ℝ] Momentum) (β : ℝ) :
    wrappedGaussian B β = cellMeasure.withDensity (periodizedGaussian B β) := by
  ext1 s hs
  rw [wrappedGaussian, Measure.map_apply (cellProjection_continuous B).measurable hs,
    gaussianVolume, withDensity_apply _ ((cellProjection_continuous B).measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator ((cellProjection_continuous B).measurable hs),
    ← lintegral_indicator hs]
  rw [lintegral_to_fractional B]
  have hp (z : ℝ × ℝ) : cellProjection B (directBasis B (momentumPair.symm z)) = pairCell z := by
    unfold cellProjection
    change fractionToCell (fractionalBasis B (directBasis B (momentumPair.symm z))) = _
    rw [directBasis, ContinuousLinearEquiv.apply_symm_apply]
    cases z
    rfl
  have he (z : ℝ × ℝ) :
      (cellProjection B ⁻¹' s).indicator (fun y => ENNReal.ofReal (gaussianDensity β y))
        (directBasis B (momentumPair.symm z)) = (pairCell ⁻¹' s).indicator
          (fractionalDensity B β) z := by
    by_cases h : pairCell z ∈ s <;> simp [Set.indicator, hp, fractionalDensity, h]
  simp_rw [he]
  rw [fundamentalBox_isFundamental.lintegral_eq_tsum'']
  have he' (n : ℤ × ℤ) (z : ℝ × ℝ) :
      (pairCell ⁻¹' s).indicator (fractionalDensity B β) (n +ᵥ z) =
        (pairCell ⁻¹' s).indicator (fun w => fractionalDensity B β (n +ᵥ w)) z := by
    by_cases h : pairCell z ∈ s <;> simp [Set.indicator, pairCell_vadd, h]
  simp_rw [he']
  have hmeas (n : ℤ × ℤ) : Measurable ((pairCell ⁻¹' s).indicator
      (fun z => fractionalDensity B β (n +ᵥ z))) := by
    apply Measurable.indicator _ (pairCell_measurable hs)
    exact (((gaussianDensity_continuous β).measurable.comp (directBasis B).continuous.measurable).comp
      (momentumPair.symm.measurable.comp (measurable_const.add measurable_id))).ennreal_ofReal
  have htarget : Measurable (s.indicator (periodizedGaussian B β)) :=
    (periodizedGaussian_measurable B β).indicator hs
  rw [← lintegral_tsum (fun n => (hmeas n).aemeasurable),
    ← lintegral_const_mul _ (Measurable.ennreal_tsum hmeas),
    ← pairCell_measurePreserving.lintegral_comp htarget]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem fundamentalBox_measurable] with z hz
  by_cases hz' : pairCell z ∈ s <;> simp [Set.indicator, periodizedGaussian,
    representative_pairCell hz, hz']

theorem periodizedGaussian_integral (B : Momentum ≃L[ℝ] Momentum) {β : ℝ} (hβ : 0 < β) :
    ∫⁻ x, periodizedGaussian B β x ∂cellMeasure = 1 := by
  have h := (wrappedGaussian_probability B hβ).measure_univ
  rw [wrappedGaussian_eq_periodized, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h
  exact h

theorem periodizedGaussian_integral_real (B : Momentum ≃L[ℝ] Momentum)
    {β : ℝ} (hβ : 0 < β) :
    ∫ x, (periodizedGaussian B β x).toReal ∂cellMeasure = 1 := by
  have h := periodizedGaussian_integral B hβ
  have hm := periodizedGaussian_measurable B β
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm (h.trans_ne ENNReal.one_ne_top)),
    h, ENNReal.toReal_one]

theorem wrappedGaussian_neg (B : Momentum ≃L[ℝ] Momentum) (β : ℝ) :
    (wrappedGaussian B β).map (fun y => -y) = wrappedGaussian B β := by
  have hneg : (gaussianVolume β).map (fun y => -y) = gaussianVolume β := by
    ext1 s hs
    rw [Measure.map_apply measurable_neg hs, gaussianVolume,
      withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs,
      ← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs]
    let f := s.indicator (fun y : Momentum => ENNReal.ofReal (gaussianDensity β y))
    have hF : Measurable f := (gaussianDensity_continuous β).measurable.ennreal_ofReal.indicator hs
    have he (y : Momentum) :
        ((fun z : Momentum => -z) ⁻¹' s).indicator
          (fun z => ENNReal.ofReal (gaussianDensity β z)) y = f (-y) := by
      by_cases hy : -y ∈ s <;> simp [f, Set.indicator, hy, gaussianDensity_neg]
    simp_rw [he]
    exact (Measure.measurePreserving_neg (volume : Measure Momentum)).lintegral_comp hF
  have hp (y : Momentum) : cellProjection B (-y) = -cellProjection B y := by
    unfold cellProjection
    rw [map_neg]
    rfl
  calc
    _ = (gaussianVolume β).map ((fun y : Cell => -y) ∘ cellProjection B) :=
      Measure.map_map measurable_neg (cellProjection_continuous B).measurable
    _ = (gaussianVolume β).map (cellProjection B ∘ fun y : Momentum => -y) := by
      congr 1
      exact funext fun y => (hp y).symm
    _ = wrappedGaussian B β := by
      rw [← Measure.map_map (cellProjection_continuous B).measurable measurable_neg, hneg]
      rfl

theorem periodizedGaussian_even_ae (B : Momentum ≃L[ℝ] Momentum) (β : ℝ) :
    (fun y => periodizedGaussian B β (-y)) =ᵐ[cellMeasure] periodizedGaussian B β := by
  let g := periodizedGaussian B β
  have hm := periodizedGaussian_measurable B β
  have hmp : MeasurePreserving (fun y : Cell => -y) cellMeasure cellMeasure :=
    (Measure.measurePreserving_neg circleMeasure).prod (Measure.measurePreserving_neg circleMeasure)
  have hmap : (cellMeasure.withDensity g).map (fun y => -y) =
      cellMeasure.withDensity (fun y => g (-y)) := by
    ext1 s hs
    rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),
      withDensity_apply _ hs, ← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs]
    have hf : Measurable (s.indicator (fun y => g (-y))) := (hm.comp measurable_neg).indicator hs
    have he (y : Cell) : ((fun z : Cell => -z) ⁻¹' s).indicator g y =
        s.indicator (fun z => g (-z)) (-y) := by
      by_cases hy : -y ∈ s <;> simp [Set.indicator, hy]
    simp_rw [he]
    exact hmp.lintegral_comp hf
  have h := wrappedGaussian_neg B β
  rw [wrappedGaussian_eq_periodized B β] at h
  apply (withDensity_eq_iff_of_sigmaFinite (hm.comp measurable_neg).aemeasurable hm.aemeasurable).1
  exact hmap.symm.trans h

theorem gaussianRealSpace_periodic_convolution (B : Momentum ≃L[ℝ] Momentum)
    {β : ℝ} (hβ : 0 < β) (U : Cell → ℝ) (hU : Measurable U) (x : Cell) :
    gaussianRealSpacePotential B β U x =
      ∫ y, (periodizedGaussian B β y).toReal * U (x - y) ∂cellMeasure := by
  have h := periodizedGaussian_integral B hβ
  have hm := periodizedGaussian_measurable B β
  have hf : StronglyMeasurable (fun y : Cell => U (x - y)) :=
    (hU.comp (measurable_const.sub measurable_id)).stronglyMeasurable
  have hflip := integral_map (μ := wrappedGaussian B β) (f := fun y => U (x - y))
    measurable_neg.aemeasurable hf.aestronglyMeasurable
  simp only [wrappedGaussian_neg, sub_neg_eq_add] at hflip
  rw [gaussianRealSpace_eq_average B hβ U hU, cellAverage, ← hflip,
    wrappedGaussian_eq_periodized,
    integral_withDensity_eq_integral_toReal_smul hm (ae_lt_top hm (h.trans_ne ENNReal.one_ne_top))]
  simp only [smul_eq_mul]

def cellPhysicalPoint (B : Momentum ≃L[ℝ] Momentum) (x : Cell) : Momentum :=
  directBasis B (momentumPair.symm (cellRepresentative x))

theorem cellPhysicalPoint_measurable (B : Momentum ≃L[ℝ] Momentum) :
    Measurable (cellPhysicalPoint B) :=
  (directBasis B).continuous.measurable.comp
    (momentumPair.symm.measurable.comp cellRepresentative_measurable)

theorem cellPhysicalPoint_preimage_null (B : Momentum ≃L[ℝ] Momentum)
    {s : Set Momentum} (hs : MeasurableSet s) (hnull : volume s = 0) :
    cellMeasure (cellPhysicalPoint B ⁻¹' s) = 0 := by
  let t := (directBasis B) ⁻¹' s
  have ht : MeasurableSet t := (directBasis B).continuous.measurable hs
  have ht0 : volume t = 0 := by
    change volume ((directBasis B).toLinearEquiv ⁻¹' s) = 0
    rw [Measure.addHaar_preimage_linearEquiv volume, hnull, mul_zero]
  have hpair : volume (momentumPair.symm ⁻¹' t) = 0 :=
    (momentumPair_measurePreserving.symm momentumPair).measure_preimage ht.nullMeasurableSet
      |>.trans ht0
  rw [← pairCell_measurePreserving.measure_preimage
    ((cellPhysicalPoint_measurable B hs).nullMeasurableSet)]
  have he : (pairCell ⁻¹' (cellPhysicalPoint B ⁻¹' s)) =ᵐ[volume.restrict fundamentalBox]
      (momentumPair.symm ⁻¹' t) := by
    filter_upwards [ae_restrict_mem fundamentalBox_measurable] with z hz
    change (cellPhysicalPoint B (pairCell z) ∈ s) =
      (directBasis B (momentumPair.symm z) ∈ s)
    rw [cellPhysicalPoint, representative_pairCell hz]
  rw [measure_congr he]
  exact le_antisymm ((Measure.restrict_le_self (s := fundamentalBox) (μ := volume) _).trans_eq
    hpair) bot_le

end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.wrappedGaussian_eq_periodized
#print axioms BlochApprox.Harmonics.periodizedGaussian_even_ae
#print axioms BlochApprox.Harmonics.gaussianRealSpace_periodic_convolution
