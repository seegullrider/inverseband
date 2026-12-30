import BlochApprox.BlochSpectrum
import BlochApprox.PlanarLattice

/-! Approximation of ordered eigenvalue profiles over the first Brillouin zone. -/

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace BigOperators Topology

noncomputable section

namespace BlochApprox.Harmonics

local instance instOrderedProfilesLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- A threshold count defined only by the coordinate eigenvalue equation.
Each eigenvector lies in `CoeffSpace`, with every reciprocal mode present. -/
def fourierEigenCountLE (e : Grid → ℝ) (B : CoeffSpace →L[ℂ] CoeffSpace)
    (n : ℕ) (t : ℝ) : Prop :=
  ∃ (v : Fin (n + 1) → CoeffSpace) (a : Fin (n + 1) → ℝ), Orthonormal ℂ v ∧
    ∀ i, a i ≤ t ∧ ∀ m, (e m : ℂ) * v i m + B (v i) m = (a i : ℂ) * v i m

theorem fourierEigenCountLE_iff (e : Grid → ℝ) (B : CoeffSpace →L[ℂ] CoeffSpace)
    (s : ℝ) (H : CoeffSpace →ₗ.[ℂ] CoeffSpace) (R : CoeffSpace →L[ℂ] CoeffSpace)
    (honto : ∀ u, ∃ v : H.domain, (v : CoeffSpace) = R u ∧ H v = u)
    (hleft : ∀ v : H.domain, R (H v) = v)
    (hR : ∀ u v, R u = v ↔ ∀ m, ((e m + s : ℝ) : ℂ) * v m + B v m = u m)
    (n : ℕ) (t : ℝ) :
    fourierEigenCountLE e B n t ↔ eigenCountLE H s n t := by
  constructor
  · rintro ⟨v, a, ho, he⟩
    have hw (i : Fin (n + 1)) :
        ∃ w : H.domain, (w : CoeffSpace) = v i ∧
          H w = ((a i + s : ℝ) : ℂ) • v i := by
      let u := ((a i + s : ℝ) : ℂ) • v i
      have hr : R u = v i := (hR u (v i)).2 fun m => by
        change ((e m + s : ℝ) : ℂ) * v i m + B (v i) m =
          ((a i + s : ℝ) : ℂ) * v i m
        push_cast
        linear_combination (he i).2 m
      obtain ⟨w, hw, hh⟩ := honto u
      exact ⟨w, hw.trans hr, hh⟩
    choose w hw hh using hw
    exact ⟨w, a, by simpa only [hw] using ho, fun i => ⟨by rw [hw, hh], (he i).1⟩⟩
  · rintro ⟨v, a, ho, he⟩
    refine ⟨fun i => (v i : CoeffSpace), a, ho, fun i => ⟨(he i).2, fun m => ?_⟩⟩
    have h := (hR (H (v i)) (v i)).1 (hleft _) m
    rw [(he i).1] at h
    change ((e m + s : ℝ) : ℂ) * (v i : CoeffSpace) m + B (v i) m =
      ((a i + s : ℝ) : ℂ) * (v i : CoeffSpace) m at h
    push_cast at h
    linear_combination h

variable {P : Type*} [NormedAddCommGroup P]

def sourceEigenCountLE (G : Grid → P) (c : ℝ) (k : P) (V : CellSource) (n : ℕ) (t : ℝ) : Prop :=
  ∃ (U : Cell → ℝ) (hU : Measurable U) (M : ℝ) (hcap : ∀ x, ‖U x‖ ≤ M),
    boundedSourceWeakDual cellMeasure U hU hcap = V ∧
    fourierEigenCountLE (fun m => c * ‖G m + k‖ ^ 2) (coefficientMultiplication U hU hcap) n t

def spectralBlochBand (G : Grid → P) (c : ℝ) (k : P) (V : CellSource) (n : ℕ) : ℝ :=
  sInf {t | sourceEigenCountLE G c k V n t}

private theorem sourceEigenCountLE_iff (G : Grid → P)
    (hG : ∀ A : ℝ, {m : Grid | ‖G m‖ ^ 2 ≤ A}.Finite)
    {c : ℝ} (hc : 0 < c) (k : P) (V : CellSource) (n : ℕ) (t : ℝ) :
    sourceEigenCountLE G c k V n t ↔ fullBlochBand G c k V n ≤ t := by
  have count (U : Cell → ℝ) (hU : Measurable U) {M : ℝ} (hcap : ∀ x, ‖U x‖ ≤ M) :
      fourierEigenCountLE (fun m => c * ‖G m + k‖ ^ 2) (coefficientMultiplication U hU hcap) n t ↔
        fullBlochBand G c k (boundedSourceWeakDual cellMeasure U hU hcap) n ≤ t := by
    obtain ⟨s, H, R, _, _, honto, hleft, hR, _, hcount⟩ :=
      exists_bloch_operator_ordered_eq G hG hc k U hU hcap
    exact (fourierEigenCountLE_iff _ _ s H R honto hleft hR n t).trans (hcount n t)
  constructor
  · rintro ⟨U, hU, M, hcap, rfl, h⟩
    exact (count U hU hcap).1 h
  · intro h
    let M := ‖WeakDual.toNormedDual V‖
    have hV : V ∈ sourceBall CellDensity M := mem_sourceBall.2 le_rfl
    obtain ⟨U, hU, hcap, hrep⟩ :=
      weakSource_exists_bounded_representative cellMeasure (norm_nonneg _) V hV
    refine ⟨U, hU, M, hcap, hrep, (count U hU hcap).2 ?_⟩
    rwa [hrep]

theorem spectralBlochBand_eq_full (G : Grid → P)
    (hG : ∀ A : ℝ, {m : Grid | ‖G m‖ ^ 2 ≤ A}.Finite)
    {c : ℝ} (hc : 0 < c) (k : P) (V : CellSource) (n : ℕ) :
    spectralBlochBand G c k V n = fullBlochBand G c k V n := by
  have he : {t | sourceEigenCountLE G c k V n t} = Ici (fullBlochBand G c k V n) :=
    Set.ext fun t => sourceEigenCountLE_iff G hG hc k V n t
  rw [spectralBlochBand, he, csInf_Ici]

section WholeZone

variable {K : Type*} [MeasurableSpace K]

def spectralBandLoss {N : ℕ} (μ : Measure K) (G : Grid → P) (c : ℝ) (k : K → P)
    (target : Fin N → Lp ℝ 2 μ) (V : CellSource) : ℝ :=
  ∑ i : Fin N, ∫ q, (spectralBlochBand G c (k q) V i - target i q) ^ 2 ∂μ

def spectralBandRms {N : ℕ} (μ : Measure K) (G : Grid → P) (c : ℝ) (k : K → P)
    (target : Fin N → Lp ℝ 2 μ) (V : CellSource) : ℝ :=
  Real.sqrt (spectralBandLoss μ G c k target V) / Real.sqrt (N : ℝ)

variable (μ : Measure K) {N : ℕ} (target : Fin N → Lp ℝ 2 μ)
  (B : Momentum ≃L[ℝ] Momentum) (k : K → Momentum)

theorem planar_spectralLoss_eq_full {c : ℝ} (hc : 0 < c) (V : CellSource) :
    spectralBandLoss μ (reciprocalVector B) c k target V =
      fullBandLoss μ (reciprocalVector B) c k target V := by
  simp only [spectralBandLoss, fullBandLoss,
    spectralBlochBand_eq_full (reciprocalVector B) (reciprocal_finite_sublevels B) hc]

theorem planar_spectralRms_eq_full {c : ℝ} (hc : 0 < c) (V : CellSource) :
    spectralBandRms μ (reciprocalVector B) c k target V =
      fullBandRms μ (reciprocalVector B) c k target V := by
  rw [spectralBandRms, fullBandRms, planar_spectralLoss_eq_full μ target B k hc]

variable [PseudoMetricSpace K] [CompactSpace K] [BorelSpace K] [IsProbabilityMeasure μ]

/-- Attainment and approximation for the physical Gaussian-smoothed spectrum
over the whole Brillouin zone, with the spectrum defined by eigenvalue counts. -/
theorem planar_gaussian_spectral_optima (hN : 0 < N) {c β M R : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hk : ∀ q, ‖k q‖ ≤ R)
    (hLip : ∀ q q', ‖k q - k q'‖ ≤ dist q q') (p : ℕ) :
    let S := sourceBall CellDensity M
    let Rms := fun V => spectralBandRms μ (reciprocalVector B) c k target
      (effectiveDual (gaussianWeight B β) V)
    ∃ V ∈ S, ∃ W ∈ finiteSources dualCellCoeff S p,
      IsMinOn Rms S V ∧ IsMinOn Rms (finiteSources dualCellCoeff S p) W ∧
      0 ≤ Rms W - Rms V ∧ Rms W - Rms V ≤ fejerError (gaussianWeight B β) M p := by
  simpa only [planar_spectralRms_eq_full μ target B k hc] using
    planar_gaussian_optima μ target B k hN hc hβ hM hR hk hLip p

/-- The direct physical model also attains its least-squares best fit, and
the optimal losses in the finite-source models converge to it. -/
theorem planar_direct_spectral_optima {c M R : ℝ} (hc : 0 < c)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hk : ∀ q, ‖k q‖ ≤ R)
    (hLip : ∀ q q', ‖k q - k q'‖ ≤ dist q q') :
    let S := sourceBall CellDensity M
    let Loss := spectralBandLoss μ (reciprocalVector B) c k target
    ∃ V ∈ S, ∃ W : ℕ → CellSource,
      IsMinOn Loss S V ∧
      (∀ p, W p ∈ finiteSources dualCellCoeff S p ∧
        IsMinOn Loss (finiteSources dualCellCoeff S p) (W p)) ∧
      Tendsto (fun p => Loss (W p)) atTop (𝓝 (Loss V)) := by
  dsimp only
  rw [show spectralBandLoss μ (reciprocalVector B) c k target =
    fullBandLoss μ (reciprocalVector B) c k target from
      funext (planar_spectralLoss_eq_full μ target B k hc)]
  exact exists_direct_finite_optima_tendsto (reciprocalVector B) hc hR hM k hk hLip
    (reciprocal_finite_sublevels B) μ target

end WholeZone

end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.spectralBlochBand_eq_full
#print axioms BlochApprox.Harmonics.planar_gaussian_spectral_optima
#print axioms BlochApprox.Harmonics.planar_direct_spectral_optima
