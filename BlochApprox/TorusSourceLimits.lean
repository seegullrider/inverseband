import BlochApprox.TorusSources
import BlochApprox.FejerLimit

/-! Coefficientwise convergence on the bounded source ball is weak-star convergence. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal Topology

noncomputable section

namespace BlochApprox.Harmonics

theorem dualCellCoeff_injOn {M : ℝ} (hM : 0 ≤ M) :
    InjOn dualCellCoeff (sourceBall CellDensity M) := by
  intro V hV W hW he
  obtain ⟨U, hU, hcapU, rfl⟩ := weakSource_exists_bounded_representative cellMeasure hM V hV
  obtain ⟨Z, hZ, hcapZ, rfl⟩ := weakSource_exists_bounded_representative cellMeasure hM W hW
  have hwave : asCellWaves U hU hcapU = asCellWaves Z hZ hcapZ := by
    apply cellFourierTransform.injective
    apply Subtype.ext
    funext m
    rw [cellFourier_asCellWaves, cellFourier_asCellWaves, ← dualCellCoeff_eq_cellCoeff U hU hcapU,
      ← dualCellCoeff_eq_cellCoeff Z hZ hcapZ, he]
  have hreal : U =ᵐ[cellMeasure] Z := by
    have hZ' := asCellWaves_ae Z hZ hcapZ
    rw [← hwave] at hZ'
    have h := (asCellWaves_ae U hU hcapU).symm.trans hZ'
    filter_upwards [h] with x hx
    exact_mod_cast hx
  apply WeakDual.toNormedDual.injective
  ext d
  change (∫ x, U x * d x ∂cellMeasure) = ∫ x, Z x * d x ∂cellMeasure
  apply integral_congr_ae
  exact hreal.mono fun x hx => congrArg (fun t => t * d x) hx

theorem tendsto_boundedSources_of_coeff {M : ℝ} (hM : 0 ≤ M)
    (V : sourceBall CellDensity M) (f : ℕ → sourceBall CellDensity M)
    (h : ∀ m, Tendsto (fun p => dualCellCoeff (f p) m) atTop (𝓝 (dualCellCoeff V m))) :
    Tendsto f atTop (𝓝 V) := by
  let I : sourceBall CellDensity M → (ℤ × ℤ → ℂ) := fun X => dualCellCoeff X
  letI : CompactSpace (sourceBall CellDensity M) := isCompact_iff_compactSpace.1 (sourceBall_compact M)
  have hI : Continuous I := continuous_pi fun m => (dualCellCoeff_continuous m).comp continuous_subtype_val
  have hinj : Function.Injective I := fun u v huv =>
    Subtype.ext (dualCellCoeff_injOn hM u.property v.property huv)
  have hclosed : IsClosedMap I := fun _ hs => (hs.isCompact.image hI).isClosed
  have hE := IsClosedEmbedding.of_continuous_injective_isClosedMap hI hinj hclosed
  exact hE.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 h)

theorem exists_weakStar_fejer_sequence {M : ℝ} (hM : 0 ≤ M)
    (V : sourceBall CellDensity M) :
    ∃ f : ℕ → sourceBall CellDensity M,
      Tendsto f atTop (𝓝 V) ∧
      ∀ p, (f p).val ∈ finiteSources dualCellCoeff (sourceBall CellDensity M) p := by
  classical
  choose W hW hmult using fun p => dualCellCoeff_fejer hM p V.val V.property
  let f : ℕ → sourceBall CellDensity M := fun p => ⟨W p, hW p⟩
  refine ⟨f, tendsto_boundedSources_of_coeff hM V f (fun m => ?_), fun p => ⟨hW p, ?_⟩⟩
  · have h := Complex.continuous_ofReal.continuousAt.tendsto.comp (fejerWeight_tendsto_one m)
    simpa only [f, hmult, Complex.ofReal_one, one_mul] using
      h.mul (tendsto_const_nhds (x := dualCellCoeff V m))
  · intro m hm
    change dualCellCoeff (W p) m = 0
    rw [hmult, fejerWeight_eq_zero_outside hm, Complex.ofReal_zero, zero_mul]

theorem exists_continuous_loss_finite_optima {M : ℝ} (hM : 0 ≤ M)
    (E : CellSource → ℝ) (hE : ContinuousOn E (sourceBall CellDensity M)) :
    ∃ V ∈ sourceBall CellDensity M, ∃ W : ℕ → CellSource,
      IsMinOn E (sourceBall CellDensity M) V ∧
      (∀ p, W p ∈ finiteSources dualCellCoeff (sourceBall CellDensity M) p ∧
        IsMinOn E (finiteSources dualCellCoeff (sourceBall CellDensity M) p) (W p)) ∧
      Tendsto (fun p => E (W p)) atTop (𝓝 (E V)) := by
  classical
  let S := sourceBall CellDensity M
  have hn : S.Nonempty := ⟨0, mem_sourceBall.2 (by simpa only [map_zero, norm_zero] using hM)⟩
  obtain ⟨V, hV, hmin⟩ := (sourceBall_compact M).exists_isMinOn hn hE
  obtain ⟨f, hf, hfmem⟩ := exists_weakStar_fejer_sequence hM (⟨V, hV⟩ : S)
  have hopt (p : ℕ) : ∃ W ∈ finiteSources dualCellCoeff S p,
      IsMinOn E (finiteSources dualCellCoeff S p) W :=
    (finiteSources_compact dualCellCoeff (sourceBall_compact M) dualCellCoeff_continuous p).exists_isMinOn
      ⟨(f p).val, hfmem p⟩ (hE.mono fun _ hx => hx.1)
  choose W hW hWmin using hopt
  have hEc : Continuous (fun X : S => E X.val) := hE.restrict
  have hEff : Tendsto (fun p => E (f p).val) atTop (𝓝 (E V)) :=
    hEc.continuousAt.tendsto.comp hf
  have hlo (p : ℕ) : E V ≤ E (W p) := hmin (hW p).1
  have hhi (p : ℕ) : E (W p) ≤ E (f p).val := hWmin p (hfmem p)
  refine ⟨V, hV, W, hmin, fun p => ⟨hW p, hWmin p⟩, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (x := E V)) hEff hlo hhi

end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.exists_weakStar_fejer_sequence
#print axioms BlochApprox.Harmonics.exists_continuous_loss_finite_optima
