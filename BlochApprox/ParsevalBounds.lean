import BlochApprox.OrderedProfiles

/-! The square-summable Fourier bound for the source cutoff. -/

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

noncomputable section

namespace BlochApprox.Harmonics

local instance instParsevalBoundsLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem cellCoeff_parseval (U : Cell → ℝ) (hU : Measurable U)
    {M : ℝ} (hcap : ∀ x, ‖U x‖ ≤ M) :
    Summable (fun m : ℤ × ℤ => ‖cellCoeff U m‖ ^ 2) ∧
      (∑' m : ℤ × ℤ, ‖cellCoeff U m‖ ^ 2) = ‖asCellWaves U hU hcap‖ ^ 2 := by
  let e := finTwoArrowEquiv ℤ
  let u := cellFourierTransform (asCellWaves U hU hcap)
  have he (m : Grid) : ‖cellCoeff U (e m)‖ ^ 2 = ‖u m‖ ^ 2 := by
    rw [cellFourier_asCellWaves]
    rfl
  constructor
  · apply e.summable_iff.1
    simpa only [Function.comp_def, he] using coeff_summable_sq u
  · rw [← e.tsum_eq (fun m => ‖cellCoeff U m‖ ^ 2)]
    simp_rw [he]
    rw [← coeff_norm_sq, show ‖u‖ = ‖asCellWaves U hU hcap‖ from
      cellFourierTransform.norm_map _]

theorem dualCellCoeff_parseval_bound {M : ℝ} (hM : 0 ≤ M) (V : CellSource)
    (hV : V ∈ sourceBall CellDensity M) :
    Summable (fun m => ‖dualCellCoeff V m‖ ^ 2) ∧
      (∑' m, ‖dualCellCoeff V m‖ ^ 2) ≤ M ^ 2 := by
  obtain ⟨U, hU, hcap, rfl⟩ := weakSource_exists_bounded_representative cellMeasure hM V hV
  simp_rw [dualCellCoeff_eq_cellCoeff]
  obtain ⟨hs, hp⟩ := cellCoeff_parseval U hU hcap
  have h := Lp.norm_le_of_ae_bound hM <|
    (asCellWaves_ae U hU hcap).mono fun x hx => by rw [hx, Complex.norm_real]; exact hcap x
  have hnorm : ‖asCellWaves U hU hcap‖ ≤ M := by
    simpa [measureUnivNNReal] using h
  exact ⟨hs, hp.trans_le (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)⟩

def fejerDefect (a : ℤ × ℤ → ℝ) (p : ℕ) (m : ℤ × ℤ) : ℝ :=
  a m * (1 - fejerWeight p m)

def fejerParsevalError (a : ℤ × ℤ → ℝ) (M : ℝ) (p : ℕ) : ℝ :=
  M * Real.sqrt (∑' m, fejerDefect a p m ^ 2)

private theorem defect_nonneg {a : ℤ × ℤ → ℝ} (ha : ∀ m, 0 ≤ a m)
    (p : ℕ) (m : ℤ × ℤ) : 0 ≤ fejerDefect a p m :=
  mul_nonneg (ha m) (sub_nonneg.2 (fejerWeight_mem_Icc p m).2)

private theorem defect_summable {a : ℤ × ℤ → ℝ} (ha : ∀ m, 0 ≤ a m)
    (hs : Summable a) (p : ℕ) : Summable (fejerDefect a p) :=
  hs.of_nonneg_of_le (defect_nonneg ha p) fun m =>
    mul_le_of_le_one_right (ha m) (sub_le_self _ (fejerWeight_mem_Icc p m).1)

theorem sq_summable_of_nonneg {ι : Type*} {f : ι → ℝ}
    (h : Summable f) (hf : ∀ i, 0 ≤ f i) : Summable (fun i => f i ^ 2) :=
  (h.mul_right (∑' i, f i)).of_nonneg_of_le (fun i => sq_nonneg _) fun i => by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (h.le_tsum i (fun j _ => hf j)) (hf i)

theorem fejerParsevalError_le {a : ℤ × ℤ → ℝ} (ha : ∀ m, 0 ≤ a m)
    (hs : Summable a) {M : ℝ} (hM : 0 ≤ M) (p : ℕ) :
    fejerParsevalError a M p ≤ fejerError a M p := by
  let d := fejerDefect a p
  have hd := defect_nonneg ha p
  have h := defect_summable ha hs p
  have hsq : (∑' m, d m ^ 2) ≤ (∑' m, d m) ^ 2 := by
    rw [pow_two, ← tsum_mul_right]
    apply (sq_summable_of_nonneg h hd).tsum_le_tsum _ (h.mul_right _)
    intro m
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (h.le_tsum m (fun j _ => hd j)) (hd m)
  unfold fejerParsevalError fejerError
  exact mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (tsum_nonneg hd))) hM

theorem smoothedField_multiplier_parseval (a : ℤ × ℤ → ℝ) (ha : ∀ m, 0 ≤ a m)
    (hs : Summable a) {M : ℝ} (hM : 0 ≤ M) {V W : CellSource}
    (hV : V ∈ sourceBall CellDensity M) (hW : W ∈ sourceBall CellDensity M) (w : ℤ × ℤ → ℝ)
    (hw : ∀ m, w m ∈ Icc (0 : ℝ) 1)
    (hcoeff : ∀ m, dualCellCoeff W m = (w m : ℂ) * dualCellCoeff V m) :
    ‖smoothedField a W - smoothedField a V‖ ≤ M * Real.sqrt (∑' m, (a m * (1 - w m)) ^ 2) := by
  let d := fun m => a m * (1 - w m)
  let u := fun m => ‖dualCellCoeff V m‖
  have hd (m) : 0 ≤ d m := mul_nonneg (ha m) (sub_nonneg.2 (hw m).2)
  have hsD : Summable d := hs.of_nonneg_of_le hd fun m =>
    mul_le_of_le_one_right (ha m) (sub_le_self _ (hw m).1)
  have hsD2 := sq_summable_of_nonneg hsD hd
  obtain ⟨hsU2, hU2⟩ := dualCellCoeff_parseval_bound hM V hV
  have hterm (b : ℤ × ℤ → ℝ) (hb : ∀ m, 0 ≤ b m) (X : CellSource) (m : ℤ × ℤ) :
      ‖term b cellMode (dualCellCoeff X) m‖ ≤ b m * ‖dualCellCoeff X m‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg (hb m) (norm_nonneg _))).2
    intro x
    change ‖((b m : ℂ) * dualCellCoeff X m) * cellCharacter m x‖ ≤ _
    rw [norm_mul, norm_mul, cellCharacter_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hb m)]
  have hsField (X : CellSource) (hX : X ∈ sourceBall CellDensity M) :
      Summable (term a cellMode (dualCellCoeff X)) :=
    ((hs.mul_right M).of_nonneg_of_le (fun _ => norm_nonneg _) fun m =>
      (hterm a ha X m).trans (mul_le_mul_of_nonneg_left (dualCellCoeff_norm_le hM X hX m)
        (ha m))).of_norm
  have hprod : Summable (fun m => d m * u m) :=
    (hsD.mul_right M).of_nonneg_of_le (fun m => mul_nonneg (hd m) (norm_nonneg _)) fun m =>
      mul_le_mul_of_nonneg_left (dualCellCoeff_norm_le hM V hV m) (hd m)
  have hcs : (∑' m, d m * u m) ≤ M * Real.sqrt (∑' m, d m ^ 2) := by
    apply hprod.tsum_le_of_sum_le
    intro s
    refine (Real.sum_mul_le_sqrt_mul_sqrt s d u).trans ?_
    rw [mul_comm]
    refine mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) hM
    · exact (Real.sqrt_le_sqrt ((hsU2.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans hU2)).trans_eq
        (Real.sqrt_sq hM)
    · exact Real.sqrt_le_sqrt (hsD2.sum_le_tsum s (fun _ _ => sq_nonneg _))
  have hdiff (m : ℤ × ℤ) : term a cellMode (dualCellCoeff V) m -
      term a cellMode (dualCellCoeff W) m = term d cellMode (dualCellCoeff V) m := by
    simp only [term, hcoeff, ← sub_smul, d, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_one]
    congr 1
    ring
  have hsum := hprod.of_nonneg_of_le (fun _ => norm_nonneg _) (hterm d hd V)
  rw [norm_sub_rev, smoothedField, smoothedField, synthesis, synthesis,
    ← (hsField V hV).tsum_sub (hsField W hW)]
  simp_rw [hdiff]
  exact (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum (hterm d hd V) hprod).trans hcs)

theorem smoothedField_fejer_parseval (a : ℤ × ℤ → ℝ) (ha : ∀ m, 0 ≤ a m)
    (hs : Summable a) {M : ℝ} (hM : 0 ≤ M) {V W : CellSource}
    (hV : V ∈ sourceBall CellDensity M) (hW : W ∈ sourceBall CellDensity M) (p : ℕ)
    (hcoeff : ∀ m, dualCellCoeff W m = (fejerWeight p m : ℂ) * dualCellCoeff V m) :
    ‖smoothedField a W - smoothedField a V‖ ≤ fejerParsevalError a M p :=
  smoothedField_multiplier_parseval a ha hs hM hV hW (fejerWeight p) (fejerWeight_mem_Icc p) hcoeff

theorem finiteSources_mono {X : Type*} (u : X → ℤ × ℤ → ℂ) (S : Set X) {p q : ℕ}
    (hpq : p ≤ q) : finiteSources u S p ⊆ finiteSources u S q := by
  intro v hv
  exact ⟨hv.1, fun m h => hv.2 m (h.imp (hpq.trans_lt) (hpq.trans_lt))⟩

section WholeZone

variable {K : Type*} [PseudoMetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [IsProbabilityMeasure μ] {N : ℕ} (target : Fin N → Lp ℝ 2 μ)
  (B : Momentum ≃L[ℝ] Momentum) (k : K → Momentum)

theorem planar_gaussian_spectral_parseval_optima (hN : 0 < N) {c β M R : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hM : 0 ≤ M) (hR : 0 ≤ R) (hk : ∀ q, ‖k q‖ ≤ R)
    (hLip : ∀ q q', ‖k q - k q'‖ ≤ dist q q') :
    let S := sourceBall CellDensity M
    let a := gaussianWeight B β
    let Rms := fun V => spectralBandRms μ (reciprocalVector B) c k target (effectiveDual a V)
    ∃ V ∈ S, ∃ W : ℕ → CellSource, IsMinOn Rms S V ∧
      (∀ p, W p ∈ finiteSources dualCellCoeff S p ∧
        IsMinOn Rms (finiteSources dualCellCoeff S p) (W p)) ∧
      (∀ p, 0 ≤ Rms (W p) - Rms V ∧ Rms (W p) - Rms V ≤ fejerParsevalError a M p) ∧
      Antitone (fun p => Rms (W p)) ∧ Tendsto (fun p => Rms (W p)) atTop (𝓝 (Rms V)) := by
  let S := sourceBall CellDensity M
  let a := gaussianWeight B β
  let Rms := fun V => spectralBandRms μ (reciprocalVector B) c k target (effectiveDual a V)
  have ha (m) : 0 ≤ a m := (Real.exp_pos _).le
  have hs := gaussianWeight_summable B hβ
  have hE : ∀ p, ∃ V ∈ S, ∃ W ∈ finiteSources dualCellCoeff S p,
      IsMinOn Rms S V ∧ IsMinOn Rms (finiteSources dualCellCoeff S p) W ∧
        0 ≤ Rms W - Rms V ∧ Rms W - Rms V ≤ fejerError a M p :=
    planar_gaussian_spectral_optima μ target B k hN hc hβ hM hR hk hLip
  obtain ⟨V, hV, _, _, hminV, _, _, _⟩ := hE 0
  have hWex (p) : ∃ W ∈ finiteSources dualCellCoeff S p,
      IsMinOn Rms (finiteSources dualCellCoeff S p) W := by
    obtain ⟨_, _, W, hW, _, hminW, _, _⟩ := hE p
    exact ⟨W, hW, hminW⟩
  choose W hW hminW using hWex
  let cap := M * ∑' m, a m
  have hcap : 0 ≤ cap := mul_nonneg hM (tsum_nonneg ha)
  let D := (concreteBlochTrialData (reciprocalVector B) (M := cap) hc hR
    k hk hLip N (reciprocal_finite_sublevels B)).toTrialData
  have hRms (X) (hX : X ∈ S) :
      Rms X = bandRms μ (D.profile (effectiveDual a X)) target := by
    rw [show Rms X = _ from planar_spectralRms_eq_full μ target B k hc (effectiveDual a X)]
    exact (concreteRms_eq_full (reciprocalVector B) hc hR hcap k hk hLip
      (reciprocal_finite_sublevels B) μ target (effectiveDual a X)
      (effectiveDual_mem hM a ha hs X hX)).symm
  have hgap (p) : 0 ≤ Rms (W p) - Rms V ∧
      Rms (W p) - Rms V ≤ fejerParsevalError a M p := by
    obtain ⟨A, hA, hcoeff⟩ := dualCellCoeff_fejer hM p V hV
    have hAp : A ∈ finiteSources dualCellCoeff S p := by
      refine ⟨hA, fun m hm => ?_⟩
      rw [hcoeff, fejerWeight_eq_zero_outside hm, Complex.ofReal_zero, zero_mul]
    have hb := smoothedField_fejer_parseval a ha hs hM hV hA p hcoeff
    have hnorm (i : Fin N) (q : K) : |D.band (effectiveDual a A) i q -
        D.band (effectiveDual a V) i q| ≤ fejerParsevalError a M p := by
      apply band_le_uniform_energy D
      intro j T ψ r
      unfold TrialData.energy
      rw [add_sub_add_left_eq_sub]
      exact (effectiveDual_pairing_diff_le a A V _ (D.density_norm_le_one j T ψ)).trans hb
    have hδ : 0 ≤ fejerParsevalError a M p := (norm_nonneg _).trans hb
    have hchange := bandRms_change_le μ hN (D.profile (effectiveDual a A))
      (D.profile (effectiveDual a V)) target hδ hnorm
    rw [← hRms A hA, ← hRms V hV] at hchange
    exact ⟨sub_nonneg.2 (hminV (hW p).1),
      (sub_le_sub_right (hminW p hAp) _).trans ((le_abs_self _).trans hchange)⟩
  refine ⟨V, hV, W, hminV, fun p => ⟨hW p, hminW p⟩, hgap,
    fun p q hpq => hminW q (finiteSources_mono dualCellCoeff S hpq (hW p) : _), ?_⟩
  · have hlim : Tendsto (fun p => Rms V + fejerError a M p) atTop (𝓝 (Rms V)) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := Rms V)).add (fejerError_tendsto_zero a M ha hs)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := Rms V)) hlim
    · exact fun p => hminV (hW p).1
    · intro p
      change Rms (W p) ≤ Rms V + fejerError a M p
      exact (sub_le_iff_le_add.1 ((hgap p).2.trans (fejerParsevalError_le ha hs hM p))).trans_eq
        (add_comm _ _)

end WholeZone

end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.cellCoeff_parseval
#print axioms BlochApprox.Harmonics.smoothedField_fejer_parseval
#print axioms BlochApprox.Harmonics.planar_gaussian_spectral_parseval_optima
