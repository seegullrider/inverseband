import BlochApprox.VariationalProfiles
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Representation of the weak-star source ball by bounded real functions. -/

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace

noncomputable section

namespace BlochApprox

local instance instBoundedSourcesLpOne : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
local instance instBoundedSourcesLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

private def lpInclusionLinear [IsFiniteMeasure μ] : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 1 μ :=
  Submodule.inclusion (show Lp.LpSubmodule ℝ ℝ 2 μ ≤ Lp.LpSubmodule ℝ ℝ 1 μ from
    Lp.antitone (by norm_num : (1 : ℝ≥0∞) ≤ 2))

private def lpInclusion [IsProbabilityMeasure μ] : Lp ℝ 2 μ →L[ℝ] Lp ℝ 1 μ :=
  (lpInclusionLinear μ).mkContinuous 1 (fun f => by
    change (eLpNorm f 1 μ).toReal ≤ 1 * (eLpNorm f 2 μ).toReal
    rw [one_mul]
    exact ENNReal.toReal_mono (Lp.memLp f).2.ne
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable f)))

private theorem lpInclusion_coe [IsProbabilityMeasure μ] (f : Lp ℝ 2 μ) :
    (lpInclusion μ f : X → ℝ) = f := rfl

section Pairing

variable (U : X → ℝ) (hU : Measurable U) {M : ℝ} (hcap : ∀ x, ‖U x‖ ≤ M)

include hcap in
private theorem sourceIntegral_bound (d : Lp ℝ 1 μ) :
    ‖∫ x, U x * d x ∂μ‖ ≤ M * ‖d‖ := by
  rw [L1.norm_eq_integral_norm, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((L1.integrable_coeFn d).norm.const_mul M)
  exact Eventually.of_forall fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hcap x) (norm_nonneg _)

def boundedSourceDual : Lp ℝ 1 μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun d => ∫ x, U x * d x ∂μ
      map_add' := fun d e => by
        have hi (v : Lp ℝ 1 μ) : Integrable (fun x => U x * v x) μ := by
          apply ((L1.integrable_coeFn v).norm.const_mul M).mono'
            (hU.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))
          exact Eventually.of_forall fun x => by
            change ‖U x * v x‖ ≤ M * ‖v x‖
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hcap x) (norm_nonneg _)
        rw [← integral_add (hi d) (hi e)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add d e] with x hx
        rw [hx, Pi.add_apply, mul_add]
      map_smul' := fun r d => by
        change (∫ x, U x * ((r • d : Lp ℝ 1 μ) x) ∂μ) = r * (∫ x, U x * d x ∂μ)
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul r d] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]
        ring }
    M (sourceIntegral_bound μ U hcap)

def boundedSourceWeakDual : WeakDual ℝ (Lp ℝ 1 μ) :=
  WeakDual.toNormedDual.symm (boundedSourceDual μ U hU hcap)

theorem boundedSourceWeakDual_apply (d : Lp ℝ 1 μ) :
    boundedSourceWeakDual μ U hU hcap d = ∫ x, U x * d x ∂μ := rfl

theorem boundedSourceWeakDual_mem (hM : 0 ≤ M) :
    boundedSourceWeakDual μ U hU hcap ∈ sourceBall (Lp ℝ 1 μ) M := by
  rw [mem_sourceBall, boundedSourceWeakDual, LinearEquiv.apply_symm_apply]
  exact LinearMap.mkContinuous_norm_le _ hM _

end Pairing

private theorem ae_le_of_all_set_integrals_le [IsFiniteMeasure μ] (f : X → ℝ) (hf : Measurable f)
    (hint : Integrable f μ) (M : ℝ)
    (h : ∀ s : Set X, MeasurableSet s → (∫ x in s, f x ∂μ) ≤ M * μ.real s) :
    ∀ᵐ x ∂μ, f x ≤ M := by
  let s := {x | M < f x}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hf
  have hi := (hint.sub (integrable_const M)).indicator hs
  have hn : 0 ≤ s.indicator (fun x => f x - M) := by
    intro x
    change (0 : ℝ) ≤ s.indicator (fun x => f x - M) x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      exact sub_nonneg.mpr (le_of_lt (show M < f x from hx))
    · rw [indicator_of_not_mem hx]
  have hz : (∫ x, s.indicator (fun x => f x - M) x ∂μ) = 0 := by
    apply le_antisymm _ (integral_nonneg (μ := μ) (f := s.indicator (fun x => f x - M)) hn)
    rw [integral_indicator hs, integral_sub hint.integrableOn (integrable_const M).integrableOn,
      setIntegral_const, smul_eq_mul]
    linarith [h s hs]
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).1 hz] with x hx
  by_cases hlt : f x ≤ M
  · exact hlt
  · rw [indicator_of_mem (show x ∈ s from lt_of_not_ge hlt), Pi.zero_apply] at hx
    linarith [lt_of_not_ge hlt]

section Representation

variable [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X]
  [IsProbabilityMeasure μ] [μ.WeaklyRegular]

/-- Every member of the real L¹ weak-star ball is integration against an
actual bounded, measurable potential. The representative is clipped on a
null set so its amplitude bound holds everywhere. -/
theorem weakSource_exists_bounded_representative {M : ℝ} (hM : 0 ≤ M)
    (V : WeakDual ℝ (Lp ℝ 1 μ)) (hV : V ∈ sourceBall (Lp ℝ 1 μ) M) :
    ∃ (U : X → ℝ) (hU : Measurable U) (hcap : ∀ x, ‖U x‖ ≤ M),
      boundedSourceWeakDual μ U hU hcap = V := by
  let A := WeakDual.toNormedDual V
  let z : Lp ℝ 2 μ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm
    (A.comp (lpInclusion μ))
  let f := (Lp.aestronglyMeasurable z).mk z
  have hf : Measurable f := (Lp.aestronglyMeasurable z).stronglyMeasurable_mk.measurable
  have hzf : (z : X → ℝ) =ᵐ[μ] f := (Lp.aestronglyMeasurable z).ae_eq_mk
  have hfi : Integrable f μ :=
    (L1.integrable_coeFn (lpInclusion μ z)).congr (by rwa [lpInclusion_coe])
  have hinner (v : Lp ℝ 2 μ) :
      A (lpInclusion μ v) = ∫ x, f x * v x ∂μ := by
    have hpair : ⟪z, v⟫_ℝ = A (lpInclusion μ v) :=
      InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := v) (y := A.comp (lpInclusion μ))
    rw [← hpair, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hzf] with x hx
    simp [hx, mul_comm, RCLike.inner_apply]
  have hset (s : Set X) (hs : MeasurableSet s) :
      |∫ x in s, f x ∂μ| ≤ M * μ.real s := by
    let v := indicatorConstLp (2 : ℝ≥0∞) hs (measure_ne_top μ s) (1 : ℝ)
    let v₁ := indicatorConstLp (1 : ℝ≥0∞) hs (measure_ne_top μ s) (1 : ℝ)
    have he : lpInclusion μ v = v₁ := by
      apply Lp.ext
      rw [lpInclusion_coe]
      exact indicatorConstLp_coeFn.trans indicatorConstLp_coeFn.symm
    have hv : A v₁ = ∫ x in s, f x ∂μ := by
      rw [← he, hinner, ← integral_indicator hs]
      apply integral_congr_ae
      filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := hs)
        (hμs := measure_ne_top μ s) (c := (1 : ℝ))] with x hx
      rw [hx]
      by_cases hxs : x ∈ s <;> simp [hxs]
    rw [← hv, ← Real.norm_eq_abs]
    have hnorm : ‖v₁‖ = μ.real s := by
      rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
      simp
    exact (A.le_opNorm v₁).trans
      (by rw [hnorm]; exact mul_le_mul_of_nonneg_right (mem_sourceBall.1 hV) (by positivity))
  have hu := ae_le_of_all_set_integrals_le μ f hf hfi M
    (fun s hs => (le_abs_self _).trans (hset s hs))
  have hl := ae_le_of_all_set_integrals_le μ (fun x => -f x) hf.neg hfi.neg M
    (fun s hs => by rw [integral_neg]; exact (neg_le_abs _).trans (hset s hs))
  let U := fun x => max (-M) (min M (f x))
  have hU : Measurable U := measurable_const.max (measurable_const.min hf)
  have hcap (x : X) : ‖U x‖ ≤ M := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hUf : U =ᵐ[μ] f := by
    filter_upwards [hu, hl] with x hux hlx
    dsimp [U]
    rw [min_eq_right hux, max_eq_right (by linarith)]
  refine ⟨U, hU, hcap, ?_⟩
  apply WeakDual.toNormedDual.injective
  rw [boundedSourceWeakDual, LinearEquiv.apply_symm_apply]
  change boundedSourceDual μ U hU hcap = A
  let C := (ContinuousMap.toLp 1 μ ℝ : C(X, ℝ) →L[ℝ] Lp ℝ 1 μ)
  have hdense : DenseRange C := ContinuousMap.toLp_denseRange ℝ μ ℝ ENNReal.one_ne_top
  have heq : (fun d => boundedSourceDual μ U hU hcap d) = (fun d => A d) := by
    refine hdense.equalizer (boundedSourceDual μ U hU hcap).continuous A.continuous ?_
    funext g
    let v := ContinuousMap.toLp 2 μ ℝ g
    have he : lpInclusion μ v = C g := by
      apply Lp.ext
      rw [lpInclusion_coe]
      exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ g).trans
        (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) μ g).symm
    change boundedSourceDual μ U hU hcap (C g) = A (C g)
    rw [← he, hinner]
    change (∫ x, U x * (lpInclusion μ v) x ∂μ) = _
    rw [lpInclusion_coe]
    apply integral_congr_ae
    exact hUf.mono fun x hx => congrArg (fun a => a * v x) hx
  ext d
  exact congrFun heq d

end Representation

end BlochApprox

#print axioms BlochApprox.weakSource_exists_bounded_representative
