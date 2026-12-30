import BlochApprox.ND.Average

/-! Cauchy--Schwarz on a translated patch. All RMS errors will use the
volume of the whole Brillouin zone in the denominator. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

def patchProb (P : Set (Mom d)) : Measure P :=
  (volume P)⁻¹ • (volume.comap Subtype.val)

def patchMap (P : Set (Mom d)) : C(P,Mom d) := ⟨Subtype.val,continuous_subtype_val⟩

variable {P : Set (Mom d)}

theorem patch_probability (hP : IsCompact P) (hp : 0 < volume P) :
    IsProbabilityMeasure (patchProb P) := by
  have hm := MeasurableEmbedding.subtype_coe hP.measurableSet
  constructor
  rw [patchProb,Measure.smul_apply,smul_eq_mul,hm.comap_apply,image_univ,Subtype.range_coe,
    ENNReal.inv_mul_cancel hp.ne' hP.measure_lt_top.ne]

theorem integral_sq_mean {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsProbabilityMeasure μ]
    {f : K → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂μ)^2 ≤ ∫ x, (f x)^2 ∂μ := by
  let m := ∫ x, f x ∂μ
  have h1 := (hf.pow 2).integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  have h2 := (hf.integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)).const_mul (2*m)
  have h : 0 ≤ ∫ x, ((f x)^2 - 2*m*f x) + m^2 ∂μ :=
    integral_nonneg fun x => by simp only [Pi.zero_apply]; nlinarith [sq_nonneg (f x - m)]
  rw [integral_add (f := fun x => (f x)^2 - 2*m*f x) (h1.sub h2) (integrable_const _),
    integral_sub h1 h2,integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul] at h
  unfold m at h
  linarith

theorem patch_bound (B : BasisD d) {O : Set (Mom d)} (ho : O ⊆ zone B)
    (hP : IsCompact P) (hp : 0 < volume P) (a : Mom d) (ha : ∀ k ∈ P, k+a ∈ O)
    {f : Mom d → ℝ} (hf : ContinuousOn f (zone B)) :
    |∫ k : P, f (k.val+a) ∂patchProb P| ≤
      (Real.sqrt (volume.real P))⁻¹ * Real.sqrt (∫ k in O, (f k)^2) := by
  letI : CompactSpace P := isCompact_iff_compactSpace.mp hP
  letI : IsProbabilityMeasure (patchProb P) := patch_probability hP hp
  have hc : Continuous (fun k : P => f (k.val+a)) :=
    hf.comp_continuous (continuous_subtype_val.add continuous_const) (fun k => ho (ha k k.2))
  have hl := integral_sq_mean (patchProb P) hc
  rw [← Real.sqrt_sq_eq_abs]
  apply (Real.sqrt_le_sqrt hl).trans
  rw [patchProb,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,
    integral_subtype_comap hP.measurableSet (fun k => f (k+a)^2)]
  have he := (measurePreserving_add_right (volume : Measure (Mom d)) a).setIntegral_image_emb
    (MeasurableEquiv.addRight a).measurableEmbedding (fun k => (f k)^2) P
  rw [← he,Real.sqrt_mul (by positivity),Real.sqrt_inv,measureReal_def]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  apply setIntegral_mono_set (((hf.pow 2).integrableOn_compact (zone_isCompact B)).mono_set ho)
    (ae_of_all _ fun k => sq_nonneg _)
  exact ae_of_all _ (image_subset_iff.mpr (fun k hk => ha k hk))

end BlochApprox.ND
