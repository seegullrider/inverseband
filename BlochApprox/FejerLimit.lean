import BlochApprox.BlochKinetic

/-! Strong L² convergence of the torus Fejér means. -/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

noncomputable section

namespace BlochApprox.Harmonics

def asCellWaves (U : Cell → ℝ) (hU : Measurable U) {M : ℝ}
    (hcap : ∀ x, ‖U x‖ ≤ M) : CellWaves :=
  (MemLp.of_bound (p := 2) (μ := cellMeasure)
    (Complex.continuous_ofReal.measurable.comp hU).aestronglyMeasurable M
    (Eventually.of_forall fun x => by simpa only [Function.comp_apply, Complex.norm_real] using hcap x)).toLp _

theorem asCellWaves_ae (U : Cell → ℝ) (hU : Measurable U) {M : ℝ}
    (hcap : ∀ x, ‖U x‖ ≤ M) : asCellWaves U hU hcap =ᵐ[cellMeasure] fun x => (U x : ℂ) :=
  MemLp.coeFn_toLp _

theorem cellFourier_asCellWaves (U : Cell → ℝ) (hU : Measurable U) {M : ℝ}
    (hcap : ∀ x, ‖U x‖ ≤ M) (m : Grid) :
    cellFourierTransform (asCellWaves U hU hcap) m = cellCoeff U (m 0, m 1) := by
  rw [cellFourierTransform_apply]
  apply integral_congr_ae
  exact (asCellWaves_ae U hU hcap).mono fun x hx =>
    congrArg (fun z => cellCharacter (-(m 0, m 1)) x * z) hx

def boundedFejerWaves (p : ℕ) (U : Cell → ℝ) (hU : Measurable U) {M : ℝ}
    (hcap : ∀ x, ‖U x‖ ≤ M) : CellWaves :=
  asCellWaves (fejerAverage p U) (fejerAverage_measurable p U hU)
    (fejer_average_bound p U M hU.aestronglyMeasurable (Eventually.of_forall hcap))

theorem boundedFejerWaves_tendsto (U : Cell → ℝ) (hU : Measurable U) {M : ℝ}
    (hcap : ∀ x, ‖U x‖ ≤ M) :
    Tendsto (fun p => boundedFejerWaves p U hU hcap) atTop (𝓝 (asCellWaves U hU hcap)) := by
  let w := asCellWaves U hU hcap
  let w' := fun p => boundedFejerWaves p U hU hcap
  let d := fun p => cellFourierTransform (w' p - w)
  let u := cellFourierTransform w
  have hd (p : ℕ) (m : Grid) : d p m = ((fejerWeight p (m 0, m 1) - 1 : ℝ) : ℂ) * u m := by
    change cellFourierTransform (w' p - w) m = _
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply]
    dsimp [w', w, u, boundedFejerWaves]
    rw [cellFourier_asCellWaves, cellFourier_asCellWaves, cellCoeff_fejerAverage p U hU hcap,
      Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
  have ht (m : Grid) : Tendsto (fun p => ‖d p m‖ ^ 2) atTop (𝓝 0) := by
    have hb := (fejerWeight_tendsto_one (m 0, m 1)).sub_const (1 : ℝ)
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hb
    have hm := hc.mul (tendsto_const_nhds (x := u m))
    simpa only [hd, sub_self, Complex.ofReal_zero, zero_mul, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      using hm.norm.pow 2
  have hb (p : ℕ) (m : Grid) : ‖‖d p m‖ ^ 2‖ ≤ ‖u m‖ ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _), hd, norm_mul, Complex.norm_real]
    apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)).2
    apply mul_le_of_le_one_left (norm_nonneg _)
    have hw := fejerWeight_mem_Icc p (m 0, m 1)
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 hw.2)]
    linarith [hw.1]
  have hall := tendsto_tsum_of_dominated_convergence (coeff_summable_sq u) ht
    (Eventually.of_forall hb)
  have hsq : Tendsto (fun p => ‖w' p - w‖ ^ 2) atTop (𝓝 0) := by
    simpa only [← coeff_norm_sq, cellFourierTransform.norm_map, d, tsum_zero] using hall
  have hn := (Real.continuous_sqrt.tendsto _).comp hsq
  apply tendsto_iff_norm_sub_tendsto_zero.2
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hn

end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.boundedFejerWaves_tendsto
