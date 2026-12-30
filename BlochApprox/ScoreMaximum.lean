import BlochApprox.TargetEquivalence

/-! A single maximizing source for any score Lipschitz in the band RMS.
Use weak-star compactness and uniform convergence of the Gaussian fields.
The choice of measurable representative need not be continuous. -/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

noncomputable section
namespace BlochApprox.Harmonics.Response

theorem rms_change_field (B : Momentum ≃L[ℝ] Momentum) {c M σ : ℝ} {N : ℕ}
    (hc : 0 < c) (hM : 0 ≤ M) (hσ : 0 < σ) (hN : 0 < N) (target : Many.Profile B N)
    (U V : BoundedCellSource M) :
    |firstZoneGaussianRms B c target hσ U - firstZoneGaussianRms B c target hσ V| ≤
      ‖smoothedField (gaussianWeight B (σ^2/2)) U.dual -
        smoothedField (gaussianWeight B (σ^2/2)) V.dual‖ := by
  let μ := brillouinMeasure B
  letI := brillouinMeasure_probability B
  let k : BrillouinZone B → Momentum := Subtype.val
  let a := gaussianWeight B (σ ^ 2 / 2)
  have hβ : 0 < σ ^ 2 / 2 := by positivity
  let Rms := fun V => spectralBandRms μ (reciprocalVector B) c k target (effectiveDual a V)
  have ha (m) : 0 ≤ a m := (Real.exp_pos _).le
  have hs := gaussianWeight_summable B hβ
  obtain ⟨R, hR, hnorm⟩ := firstBrillouinZone_bounded B
  have hk (q : BrillouinZone B) : ‖k q‖ ≤ R := hnorm q.val q.property
  have hLip (q q' : BrillouinZone B) : ‖k q - k q'‖ ≤ dist q q' :=
    (dist_eq_norm q.val q'.val).symm.le
  let cap := M * ∑' m, a m
  have hcap : 0 ≤ cap := mul_nonneg hM (tsum_nonneg ha)
  let D := (concreteBlochTrialData (reciprocalVector B) (M := cap) hc hR
    k hk hLip N (reciprocal_finite_sublevels B)).toTrialData
  have hRms (X) (hX : X ∈ sourceBall CellDensity M) :
      Rms X = bandRms μ (D.profile (effectiveDual a X)) target := by
    rw [show Rms X = _ from planar_spectralRms_eq_full μ target B k hc (effectiveDual a X)]
    exact (concreteRms_eq_full (reciprocalVector B) hc hR hcap k hk hLip
      (reciprocal_finite_sublevels B) μ target (effectiveDual a X)
      (effectiveDual_mem hM a ha hs X hX)).symm
  have he (Y : BoundedCellSource M) :
      firstZoneGaussianRms B c target hσ Y = bandRms μ (D.profile (effectiveDual a Y.dual)) target := by
    unfold firstZoneGaussianRms firstZoneRms
    rw [boundedGaussian_dual]
    exact hRms Y.dual (Y.dual_mem hM)
  rw [he, he]
  apply bandRms_change_le μ hN _ _ target (norm_nonneg _)
  intro i q
  apply band_le_uniform_energy D
  intro j T ψ r
  unfold TrialData.energy
  rw [add_sub_add_left_eq_sub]
  exact effectiveDual_pairing_diff_le a _ _ _ (D.density_norm_le_one j T ψ)

theorem maximum_of_rms_lipschitz (B : Momentum ≃L[ℝ] Momentum) {c M σ : ℝ}
    (hc : 0 < c) (hM : 0 < M) (hσ : 0 < σ)
    (F : BoundedCellSource M → ℝ) {C : ℝ} (hC : 0 < C)
    (hlip : ∀ V U, |F V - F U| ≤
      C * firstZoneGaussianRms B c (Many.target B hc hσ 1 V) hσ U) :
    ∃ V, ∀ U, F U ≤ F V := by
  classical
  let a := gaussianWeight B (σ^2/2)
  have ha (m) : 0 ≤ a m := (Real.exp_pos _).le
  have hs : Summable a := gaussianWeight_summable B (by positivity)
  have hF (V U : BoundedCellSource M) :
      |F V - F U| ≤ C * ‖smoothedField a V.dual - smoothedField a U.dual‖ := by
    have hr := rms_change_field B hc hM.le hσ (by decide : 0 < 1) (Many.target B hc hσ 1 V) U V
    rw [Many.self, sub_zero, norm_sub_rev] at hr
    exact (hlip V U).trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hr) hC.le)
  choose rep hrep using fun X : sourceBall CellDensity M =>
    BoundedCellSource.exists_of_dual hM.le X.property
  let E := fun X => F (rep X)
  let G := fun X : sourceBall CellDensity M => smoothedField a X.val
  have hG : Continuous G := continuousOn_iff_continuous_restrict.mp
    (synthesis_continuousOn a cellMode dualCellCoeff M ha hs cellMode_norm_le
      (fun m => (dualCellCoeff_continuous m).continuousOn) (dualCellCoeff_norm_le hM.le))
  have hE : Continuous E := by
    apply continuous_iff_continuousAt.mpr
    intro X
    refine Metric.continuousAt_iff'.mpr (fun ε hε => ?_)
    filter_upwards [Metric.continuousAt_iff'.mp (hG.continuousAt (x:=X))
      (ε / C) (by positivity)] with Y hY
    have h := hF (rep Y) (rep X)
    rw [hrep, hrep] at h
    rw [dist_eq_norm, lt_div_iff₀' hC] at hY
    rw [Real.dist_eq]
    exact h.trans_lt hY
  letI : CompactSpace (sourceBall CellDensity M) :=
    isCompact_iff_compactSpace.mp (sourceBall_compact M)
  have h0 : (0 : CellSource) ∈ sourceBall CellDensity M :=
    mem_sourceBall.mpr (by simpa only [map_zero, norm_zero] using hM.le)
  obtain ⟨X, _, hx⟩ := isCompact_univ.exists_isMaxOn ⟨⟨0,h0⟩, mem_univ _⟩ hE.continuousOn
  refine ⟨rep X, fun U => ?_⟩
  let Y : sourceBall CellDensity M := ⟨U.dual,U.dual_mem hM.le⟩
  have hy := hF (rep Y) U
  rw [hrep, show Y.val = U.dual from rfl, sub_self, norm_zero, mul_zero,
    abs_nonpos_iff, sub_eq_zero] at hy
  rw [← hy]
  exact hx (mem_univ Y)

end BlochApprox.Harmonics.Response

#print axioms BlochApprox.Harmonics.Response.rms_change_field
#print axioms BlochApprox.Harmonics.Response.maximum_of_rms_lipschitz
