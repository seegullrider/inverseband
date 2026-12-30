import BlochApprox.BoundedSources
import BlochApprox.TorusFourier

/-! Bounded real multiplication on torus L² and its Rayleigh pairing. -/

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section

namespace BlochApprox.Harmonics

local instance instBlochMultiplicationLpOne : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
local instance instBlochMultiplicationLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance instBlochMultiplicationLpInfinity : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩

private theorem source_memLp_top (U : Cell → ℝ) (hU : Measurable U) {M : ℝ}
    (hcap : ∀ x, ‖U x‖ ≤ M) : MemLp (fun x => (U x : ℂ)) ∞ cellMeasure := by
  apply MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hU).aestronglyMeasurable M
  exact Eventually.of_forall fun x => by simpa only [Function.comp_apply, Complex.norm_real] using hcap x

def sourceAsLpTop (U : Cell → ℝ) (hU : Measurable U) {M : ℝ}
    (hcap : ∀ x, ‖U x‖ ≤ M) : Lp ℂ ∞ cellMeasure :=
  (source_memLp_top U hU hcap).toLp _

theorem sourceAsLpTop_ae (U : Cell → ℝ) (hU : Measurable U) {M : ℝ}
    (hcap : ∀ x, ‖U x‖ ≤ M) :
    sourceAsLpTop U hU hcap =ᵐ[cellMeasure] fun x => (U x : ℂ) :=
  MemLp.coeFn_toLp (source_memLp_top U hU hcap)

def waveMultiplication (U : Cell → ℝ) (hU : Measurable U) {M : ℝ}
    (hcap : ∀ x, ‖U x‖ ≤ M) : CellWaves →L[ℂ] CellWaves :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL cellMeasure ∞ 2 2 (sourceAsLpTop U hU hcap)

theorem waveMultiplication_ae (U : Cell → ℝ) (hU : Measurable U) {M : ℝ}
    (hcap : ∀ x, ‖U x‖ ≤ M) (f : CellWaves) :
    waveMultiplication U hU hcap f =ᵐ[cellMeasure] fun x => (U x : ℂ) * f x := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := (2 : ℝ≥0∞))
    (sourceAsLpTop U hU hcap) f, sourceAsLpTop_ae U hU hcap] with x hmul hsrc
  change waveMultiplication U hU hcap f x = sourceAsLpTop U hU hcap x * f x at hmul
  rw [hmul, hsrc]

theorem waveMultiplication_symmetric (U : Cell → ℝ) (hU : Measurable U) {M : ℝ}
    (hcap : ∀ x, ‖U x‖ ≤ M) : (waveMultiplication U hU hcap).toLinearMap.IsSymmetric := by
  intro f g
  change ⟪waveMultiplication U hU hcap f, g⟫_ℂ = ⟪f, waveMultiplication U hU hcap g⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [waveMultiplication_ae U hU hcap f, waveMultiplication_ae U hU hcap g]
    with x hf hg
  simp only [RCLike.inner_apply, hf, hg, map_mul, Complex.conj_ofReal]
  ring

theorem waveMultiplication_rayleigh (U : Cell → ℝ) (hU : Measurable U) {M : ℝ}
    (hcap : ∀ x, ‖U x‖ ≤ M) (f : CellWaves) :
    ⟪f, waveMultiplication U hU hcap f⟫_ℂ =
      (boundedSourceWeakDual cellMeasure U hU hcap (waveDensity cellMeasure f) : ℂ) := by
  rw [boundedSourceWeakDual_apply, L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [waveMultiplication_ae U hU hcap f, waveDensity_ae cellMeasure f] with x hx hd
  simp only [RCLike.inner_apply, hx, hd, Complex.ofReal_mul, Complex.sq_norm]
  rw [mul_assoc, Complex.mul_conj]

end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.waveMultiplication_symmetric
#print axioms BlochApprox.Harmonics.waveMultiplication_rayleigh
