import BlochApprox.BlochVariational
import BlochApprox.TorusSourceLimits

/-! Integrated estimates for profiles of the two-dimensional quadratic form. -/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

namespace BlochApprox.Harmonics

local instance instCellProfilesLpOne : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
local instance instCellProfilesLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {P K : Type*} [NormedAddCommGroup P] [PseudoMetricSpace K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- The integrated error of the unrestricted continuum Rayleigh-quotient bands. -/
def fullBandLoss {N : ℕ} (μ : Measure K) (G : Grid → P) (c : ℝ) (k : K → P)
    (target : Fin N → Lp ℝ 2 μ) (V : CellSource) : ℝ :=
  ∑ i : Fin N, ∫ q, (fullBlochBand G c (k q) V i - target i q) ^ 2 ∂μ

def fullBandRms {N : ℕ} (μ : Measure K) (G : Grid → P) (c : ℝ) (k : K → P)
    (target : Fin N → Lp ℝ 2 μ) (V : CellSource) : ℝ :=
  Real.sqrt (fullBandLoss μ G c k target V) / Real.sqrt (N : ℝ)

variable (G : Grid → P) {c R M : ℝ} (hc : 0 < c) (hR : 0 ≤ R) (hM : 0 ≤ M)
  (k : K → P) (hk : ∀ q, ‖k q‖ ≤ R) (hmomentum : ∀ q q', ‖k q - k q'‖ ≤ dist q q')
  (hfinite : ∀ A : ℝ, {m : Grid | ‖G m‖ ^ 2 ≤ A}.Finite)
  (μ : Measure K) [IsProbabilityMeasure μ] {N : ℕ} (target : Fin N → Lp ℝ 2 μ)

include hM in
theorem concreteLoss_eq_full (V : CellSource) (hV : V ∈ sourceBall CellDensity M) :
    (concreteBlochTrialData G (M := M) hc hR k hk hmomentum N hfinite).toTrialData.loss
      μ target V = fullBandLoss μ G c k target V := by
  rw [TrialData.loss_eq_integral, fullBandLoss]
  simp only [concreteBlochBand_eq_full G hc hR hM k hk hmomentum N hfinite V hV]

include hM in
theorem concreteRms_eq_full (V : CellSource) (hV : V ∈ sourceBall CellDensity M) :
    bandRms μ ((concreteBlochTrialData G (M := M) hc hR k hk hmomentum N hfinite).toTrialData.profile
      V) target = fullBandRms μ G c k target V := by
  rw [bandRms_eq, fullBandRms, ← concreteLoss_eq_full G hc hR hM k hk hmomentum hfinite μ target V hV]
  rfl

include hc hR hM hk hmomentum hfinite in
/-- A best direct-potential fit is attained by a bounded real measurable
function, with all harmonics allowed and with the full-zone integral. -/
theorem exists_best_fit_cell_potential :
    ∃ (U : Cell → ℝ) (hU : Measurable U) (hcap : ∀ x, ‖U x‖ ≤ M),
      ∀ (W : Cell → ℝ) (hW : Measurable W) (hcapW : ∀ x, ‖W x‖ ≤ M),
        fullBandLoss μ G c k target (boundedSourceWeakDual cellMeasure U hU hcap) ≤
          fullBandLoss μ G c k target (boundedSourceWeakDual cellMeasure W hW hcapW) := by
  let F := concreteBlochTrialData G (M := M) hc hR k hk hmomentum N hfinite
  obtain ⟨V, hV, hbest⟩ := F.exists_best_fit μ hM target
  obtain ⟨U, hU, hcap, hrep⟩ := weakSource_exists_bounded_representative cellMeasure hM V hV
  refine ⟨U, hU, hcap, fun W hW hcapW => ?_⟩
  let X := boundedSourceWeakDual cellMeasure W hW hcapW
  have hX : X ∈ sourceBall CellDensity M := boundedSourceWeakDual_mem cellMeasure W hW hcapW hM
  change fullBandLoss μ G c k target (boundedSourceWeakDual cellMeasure U hU hcap) ≤
    fullBandLoss μ G c k target X
  rw [hrep, ← concreteLoss_eq_full G hc hR hM k hk hmomentum hfinite μ target V hV,
    ← concreteLoss_eq_full G hc hR hM k hk hmomentum hfinite μ target X hX]
  exact hbest X hX

include hc hR hM hk hmomentum hfinite in
/-- The exact optimal integrated losses for finite-source truncations converge
to the full optimum even when there is no Gaussian smoothing. -/
theorem exists_direct_finite_optima_tendsto :
    ∃ V ∈ sourceBall CellDensity M, ∃ W : ℕ → CellSource,
      IsMinOn (fullBandLoss μ G c k target) (sourceBall CellDensity M) V ∧
      (∀ p, W p ∈ finiteSources dualCellCoeff (sourceBall CellDensity M) p ∧
        IsMinOn (fullBandLoss μ G c k target)
          (finiteSources dualCellCoeff (sourceBall CellDensity M) p) (W p)) ∧
      Tendsto (fun p => fullBandLoss μ G c k target (W p))
        atTop (𝓝 (fullBandLoss μ G c k target V)) := by
  let F := concreteBlochTrialData G (M := M) hc hR k hk hmomentum N hfinite
  let D := F.toTrialData
  let S := sourceBall CellDensity M
  let E := fun V => D.loss μ target V
  have hE : ContinuousOn E S := D.loss_continuousOn μ hM target
  obtain ⟨V, hV, W, hmin, hW, hlim⟩ := exists_continuous_loss_finite_optima hM E hE
  have he (X : CellSource) (hX : X ∈ S) : E X = fullBandLoss μ G c k target X :=
    concreteLoss_eq_full G hc hR hM k hk hmomentum hfinite μ target X hX
  refine ⟨V, hV, W, fun X hX => ?_, fun p => ⟨(hW p).1, fun X hX => ?_⟩, ?_⟩
  · change fullBandLoss μ G c k target V ≤ fullBandLoss μ G c k target X
    rw [← he _ hV, ← he _ hX]
    exact hmin hX
  · change fullBandLoss μ G c k target (W p) ≤ fullBandLoss μ G c k target X
    rw [← he _ (hW p).1.1, ← he _ hX.1]
    exact (hW p).2 hX
  · rwa [show (fun p => E (W p)) = (fun p => fullBandLoss μ G c k target (W p)) from
        funext fun p => he _ (hW p).1.1, he _ hV] at hlim

include hc hR hM hk hmomentum hfinite in
/-- Sharp comparison in the full form and on the same real-source ball,
with finite-cutoff feasibility obtained from the actual torus Fejér means. -/
theorem exists_best_fit_cell_smoothed_gap (hN : 0 < N) (a : ℤ × ℤ → ℝ)
    (ha : ∀ m, 0 ≤ a m) (hs : Summable a) (p : ℕ) :
    ∃ V ∈ sourceBall CellDensity M, ∃ W ∈ finiteSources dualCellCoeff (sourceBall CellDensity M) p,
      IsMinOn (fun X => fullBandRms μ G c k target (effectiveDual a X)) (sourceBall CellDensity M) V ∧
      IsMinOn (fun X => fullBandRms μ G c k target (effectiveDual a X))
        (finiteSources dualCellCoeff (sourceBall CellDensity M) p) W ∧
      0 ≤ fullBandRms μ G c k target (effectiveDual a W) -
        fullBandRms μ G c k target (effectiveDual a V) ∧
      fullBandRms μ G c k target (effectiveDual a W) -
        fullBandRms μ G c k target (effectiveDual a V) ≤ fejerError a M p := by
  let B := M * ∑' m, a m
  have hB : 0 ≤ B := mul_nonneg hM (tsum_nonneg ha)
  let F := concreteBlochTrialData G (M := B) hc hR k hk hmomentum N hfinite
  obtain ⟨V, hV, W, hW, hminV, hminW, hlo, hhi⟩ :=
    exists_torus_bandRms_optima_fejer_gap hN F.toTrialData μ target hM a ha hs p
  have he (X : CellSource) (hX : X ∈ sourceBall CellDensity M) :
      bandRms μ (F.toTrialData.profile (effectiveDual a X)) target =
        fullBandRms μ G c k target (effectiveDual a X) :=
    concreteRms_eq_full G hc hR hB k hk hmomentum hfinite μ target (effectiveDual a X)
      (effectiveDual_mem hM a ha hs X hX)
  refine ⟨V, hV, W, hW, fun X hX => ?_, fun X hX => ?_, ?_, ?_⟩
  · change fullBandRms μ G c k target (effectiveDual a V) ≤
      fullBandRms μ G c k target (effectiveDual a X)
    rw [← he _ hV, ← he _ hX]
    exact hminV hX
  · change fullBandRms μ G c k target (effectiveDual a W) ≤
      fullBandRms μ G c k target (effectiveDual a X)
    rw [← he _ hW.1, ← he _ hX.1]
    exact hminW hX
  · rw [← he _ hW.1, ← he _ hV]
    exact hlo
  · rw [← he _ hW.1, ← he _ hV]
    exact hhi

end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.exists_best_fit_cell_potential
#print axioms BlochApprox.Harmonics.exists_best_fit_cell_smoothed_gap
#print axioms BlochApprox.Harmonics.exists_direct_finite_optima_tendsto
