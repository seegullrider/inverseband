import BlochApprox.BrillouinZone
import BlochApprox.CellPeriodization
import BlochApprox.ParsevalBounds

/-! Approximation of band profiles for bounded functions and Gaussian smoothing. -/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

noncomputable section

namespace BlochApprox.Harmonics

local instance instGaussianProfilesLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

structure BoundedCellSource (M : ℝ) where
  value : Cell → ℝ
  measurable_value : Measurable value
  cap : ∀ x, ‖value x‖ ≤ M

def BoundedCellSource.dual {M : ℝ} (U : BoundedCellSource M) : CellSource :=
  boundedSourceWeakDual cellMeasure U.value U.measurable_value U.cap

theorem BoundedCellSource.dual_mem {M : ℝ} (hM : 0 ≤ M) (U : BoundedCellSource M) :
    U.dual ∈ sourceBall CellDensity M :=
  boundedSourceWeakDual_mem cellMeasure U.value U.measurable_value U.cap hM

theorem BoundedCellSource.exists_of_dual {M : ℝ} (hM : 0 ≤ M)
    {V : CellSource} (hV : V ∈ sourceBall CellDensity M) :
    ∃ U : BoundedCellSource M, U.dual = V := by
  obtain ⟨U, hU, hcap, he⟩ := weakSource_exists_bounded_representative cellMeasure hM V hV
  exact ⟨⟨U, hU, hcap⟩, he⟩

def boundedCutoff {M : ℝ} (p : ℕ) : Set (BoundedCellSource M) :=
  {U | ∀ m : ℤ × ℤ, p < m.1.natAbs ∨ p < m.2.natAbs → cellCoeff U.value m = 0}

theorem mem_boundedCutoff_iff {M : ℝ} (hM : 0 ≤ M) (U : BoundedCellSource M) (p : ℕ) :
    U ∈ boundedCutoff p ↔ U.dual ∈ finiteSources dualCellCoeff (sourceBall CellDensity M) p := by
  simp only [boundedCutoff, finiteSources, mem_inter_iff, mem_setOf_eq,
    U.dual_mem hM, true_and]
  simp only [BoundedCellSource.dual, dualCellCoeff_eq_cellCoeff]

def boundedGaussian {M : ℝ} (B : Momentum ≃L[ℝ] Momentum) {β : ℝ} (hβ : 0 < β)
    (U : BoundedCellSource M) : BoundedCellSource M :=
  ⟨gaussianRealSpacePotential B β U.value,
    gaussianRealSpace_measurable B hβ U.value U.measurable_value,
    gaussianRealSpace_bound B hβ U.value U.measurable_value U.cap⟩

theorem boundedGaussian_dual {M : ℝ} (B : Momentum ≃L[ℝ] Momentum) {β : ℝ} (hβ : 0 < β)
    (U : BoundedCellSource M) :
    (boundedGaussian B hβ U).dual = effectiveDual (gaussianWeight B β) U.dual :=
  gaussianRealSpace_effectiveDual B hβ U.value U.measurable_value U.cap

section FirstZone

variable {M : ℝ} {N : ℕ} (B : Momentum ≃L[ℝ] Momentum) (c : ℝ)
  (target : Fin N → Lp ℝ 2 (brillouinMeasure B))

def firstZoneRms (U : BoundedCellSource M) : ℝ :=
  spectralBandRms (brillouinMeasure B) (reciprocalVector B) c
    (Subtype.val : BrillouinZone B → Momentum) target U.dual

def firstZoneGaussianRms {σ : ℝ} (hσ : 0 < σ) (U : BoundedCellSource M) : ℝ :=
  firstZoneRms B c target (boundedGaussian B (β := σ ^ 2 / 2) (by positivity) U)

theorem firstZone_direct_approximation (hc : 0 < c) (hM : 0 ≤ M) :
    let Rms := firstZoneRms B c target (M := M)
    ∃ U : BoundedCellSource M, ∃ W : ℕ → BoundedCellSource M,
      IsMinOn Rms univ U ∧
      (∀ p, W p ∈ boundedCutoff p ∧ IsMinOn Rms (boundedCutoff p) (W p)) ∧
      Antitone (fun p => Rms (W p)) ∧ Tendsto (fun p => Rms (W p)) atTop (𝓝 (Rms U)) := by
  dsimp only
  let μ := brillouinMeasure B
  letI := brillouinMeasure_probability B
  let k : BrillouinZone B → Momentum := Subtype.val
  obtain ⟨R, hR, hnorm⟩ := firstBrillouinZone_bounded B
  let S := sourceBall CellDensity M
  let J := spectralBandLoss μ (reciprocalVector B) c k target
  have hk (q : BrillouinZone B) : ‖k q‖ ≤ R := hnorm q.val q.property
  have hLip (q q' : BrillouinZone B) : ‖k q - k q'‖ ≤ dist q q' :=
    (dist_eq_norm q.val q'.val).symm.le
  obtain ⟨V, hV, X, hmin, hX, hlim⟩ := planar_direct_spectral_optima μ target B k
    hc hM hR hk hLip
  obtain ⟨U, hU⟩ := BoundedCellSource.exists_of_dual hM hV
  have hreps (p) : ∃ U : BoundedCellSource M, U.dual = X p :=
    BoundedCellSource.exists_of_dual hM (hX p).1.1
  choose W hW using hreps
  have hRms (Y : BoundedCellSource M) :
      firstZoneRms B c target Y = Real.sqrt (J Y.dual) / Real.sqrt (N : ℝ) := rfl
  have hmono {x y : ℝ} (h : x ≤ y) :
      Real.sqrt x / Real.sqrt (N : ℝ) ≤ Real.sqrt y / Real.sqrt (N : ℝ) :=
    div_le_div_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _)
  have hWcap (p) : W p ∈ boundedCutoff p := by
    rw [mem_boundedCutoff_iff hM, hW]
    exact (hX p).1
  refine ⟨U, W, ?_, fun p => ⟨hWcap p, ?_⟩, ?_, ?_⟩
  · intro Z _
    change firstZoneRms B c target U ≤ firstZoneRms B c target Z
    rw [hRms U, hRms Z, hU]
    exact hmono (hmin (Z.dual_mem hM))
  · intro Z hZ
    change firstZoneRms B c target (W p) ≤ firstZoneRms B c target Z
    rw [hRms (W p), hRms Z, hW]
    exact hmono ((hX p).2 ((mem_boundedCutoff_iff hM Z p).1 hZ))
  · intro p q hpq
    change firstZoneRms B c target (W q) ≤ firstZoneRms B c target (W p)
    rw [hRms, hRms, hW, hW]
    exact hmono ((hX q).2 (finiteSources_mono dualCellCoeff S hpq (hX p).1))
  · simp_rw [hRms, hW, hU]
    exact ((Real.continuous_sqrt.continuousAt.tendsto.comp hlim).div_const _)

theorem firstZone_gaussian_approximation (hc : 0 < c) (hM : 0 ≤ M) (hN : 0 < N)
    {σ : ℝ} (hσ : 0 < σ) :
    let Rms := firstZoneGaussianRms B c target (M := M) hσ
    let a := gaussianWeight B (σ ^ 2 / 2)
    ∃ U : BoundedCellSource M, ∃ W : ℕ → BoundedCellSource M,
      IsMinOn Rms univ U ∧
      (∀ p, W p ∈ boundedCutoff p ∧ IsMinOn Rms (boundedCutoff p) (W p)) ∧
      (∀ p, 0 ≤ Rms (W p) - Rms U ∧
        Rms (W p) - Rms U ≤ fejerParsevalError a M p ∧
        fejerParsevalError a M p ≤ fejerError a M p ∧
        fejerError a M p ≤ M * (∑' m, a m * indexSize m) / ((p : ℝ) + 1)) ∧
      Antitone (fun p => Rms (W p)) ∧ Tendsto (fun p => Rms (W p)) atTop (𝓝 (Rms U)) := by
  dsimp only
  let μ := brillouinMeasure B
  letI := brillouinMeasure_probability B
  let k : BrillouinZone B → Momentum := Subtype.val
  let a := gaussianWeight B (σ ^ 2 / 2)
  have hβ : 0 < σ ^ 2 / 2 := by positivity
  let F := fun V => spectralBandRms μ (reciprocalVector B) c k target (effectiveDual a V)
  obtain ⟨R, hR, hnorm⟩ := firstBrillouinZone_bounded B
  have hk (q : BrillouinZone B) : ‖k q‖ ≤ R := hnorm q.val q.property
  have hLip (q q' : BrillouinZone B) : ‖k q - k q'‖ ≤ dist q q' :=
    (dist_eq_norm q.val q'.val).symm.le
  obtain ⟨V, hV, X, hmin, hX, hgap, hant, hlim⟩ :=
    planar_gaussian_spectral_parseval_optima μ target B k hN hc hβ hM hR hk hLip
  obtain ⟨U, hU⟩ := BoundedCellSource.exists_of_dual hM hV
  have hreps (p) : ∃ U : BoundedCellSource M, U.dual = X p :=
    BoundedCellSource.exists_of_dual hM (hX p).1.1
  choose W hW using hreps
  have he (Y : BoundedCellSource M) : firstZoneGaussianRms B c target hσ Y = F Y.dual := by
    unfold firstZoneGaussianRms firstZoneRms F
    rw [boundedGaussian_dual]
  have hWcap (p) : W p ∈ boundedCutoff p := by
    rw [mem_boundedCutoff_iff hM, hW]
    exact (hX p).1
  refine ⟨U, W, ?_, fun p => ⟨hWcap p, ?_⟩, ?_, ?_, ?_⟩
  · intro Z _
    change firstZoneGaussianRms B c target hσ U ≤ firstZoneGaussianRms B c target hσ Z
    rw [he U, he Z, hU]
    exact hmin (Z.dual_mem hM)
  · intro Z hZ
    change firstZoneGaussianRms B c target hσ (W p) ≤ firstZoneGaussianRms B c target hσ Z
    rw [he (W p), he Z, hW]
    exact (hX p).2 ((mem_boundedCutoff_iff hM Z p).1 hZ)
  · intro p
    rw [he, he, hW, hU]
    exact ⟨(hgap p).1, (hgap p).2, fejerParsevalError_le (fun _ => (Real.exp_pos _).le)
      (gaussianWeight_summable B hβ) hM p, gaussianCutoffBound B hβ hM p⟩
  · simpa only [he, hW] using hant
  · simpa only [he, hW, hU] using hlim

end FirstZone

end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.firstZone_direct_approximation
#print axioms BlochApprox.Harmonics.firstZone_gaussian_approximation
