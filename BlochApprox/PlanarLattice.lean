import BlochApprox.CellProfiles

/-! Gaussian smoothing on a fixed, arbitrary nondegenerate planar reciprocal lattice. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

namespace BlochApprox.Harmonics

abbrev Momentum := EuclideanSpace ℝ (Fin 2)

private def gridIndex : Grid ≃ ℤ × ℤ where
  toFun m := (m 0, m 1)
  invFun m := ![m.1, m.2]
  left_inv m := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

@[simp] private theorem gridIndex_symm_zero (m : ℤ × ℤ) : gridIndex.symm m 0 = m.1 := rfl
@[simp] private theorem gridIndex_symm_one (m : ℤ × ℤ) : gridIndex.symm m 1 = m.2 := rfl

def reciprocalVector (B : Momentum ≃L[ℝ] Momentum) (m : Grid) : Momentum :=
  B ((WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i => (m i : ℝ))

private theorem reciprocal_growth (B : Momentum ≃L[ℝ] Momentum) :
    ∃ b : ℝ, 0 < b ∧ ∀ m : Grid,
      b * ((m 0 : ℝ)^2 + (m 1 : ℝ)^2) ≤ ‖reciprocalVector B m‖ ^ 2 := by
  let L := ‖B.symm.toContinuousLinearMap‖ + 1
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨(1 / L)^2, by positivity, fun m => ?_⟩
  let x : Momentum := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i => (m i : ℝ)
  have hx : ‖x‖ ^ 2 = (m 0 : ℝ)^2 + (m 1 : ℝ)^2 := by
    rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_two]
    simp [x, Real.norm_eq_abs, sq_abs]
  have h := B.symm.toContinuousLinearMap.le_opNorm (B x)
  change ‖B.symm (B x)‖ ≤ ‖B.symm.toContinuousLinearMap‖ * ‖B x‖ at h
  rw [B.symm_apply_apply] at h
  have h' : ‖x‖ / L ≤ ‖B x‖ := (div_le_iff₀ hL).2
    (h.trans (by dsimp [L]; nlinarith [norm_nonneg (B x)]))
  have hsq := (sq_le_sq₀ (div_nonneg (norm_nonneg x) hL.le) (norm_nonneg (B x))).2 h'
  rw [← hx]
  change (1 / L) ^ 2 * ‖x‖ ^ 2 ≤ ‖B x‖ ^ 2
  convert hsq using 1
  ring

theorem reciprocal_finite_sublevels (B : Momentum ≃L[ℝ] Momentum) (A : ℝ) :
    {m : Grid | ‖reciprocalVector B m‖ ^ 2 ≤ A}.Finite := by
  obtain ⟨b, hb, hbound⟩ := reciprocal_growth B
  let e := gridIndex
  have hf := finite_sublevels_2d (fun m => ‖reciprocalVector B (e.symm m)‖ ^ 2) hb
    (fun m => by simpa only [e, gridIndex_symm_zero, gridIndex_symm_one] using hbound (e.symm m)) A
  apply (hf.image e.symm).subset
  intro m hm
  refine ⟨e m, ?_, e.symm_apply_apply m⟩
  simpa only [mem_setOf_eq, e.symm_apply_apply] using hm

def gaussianWeight (B : Momentum ≃L[ℝ] Momentum) (β : ℝ) (m : ℤ × ℤ) : ℝ :=
  Real.exp (-β * ‖reciprocalVector B (gridIndex.symm m)‖ ^ 2)

theorem gaussianWeight_summable (B : Momentum ≃L[ℝ] Momentum) {β : ℝ} (hβ : 0 < β) :
    Summable (gaussianWeight B β) := by
  obtain ⟨b, hb, hbound⟩ := reciprocal_growth B
  exact gaussian_summable_2d (fun m => ‖reciprocalVector B (gridIndex.symm m)‖ ^ 2)
    hβ hb (fun m => by simpa only [gridIndex_symm_zero, gridIndex_symm_one] using hbound (gridIndex.symm m))

theorem gaussianWeight_first_moment (B : Momentum ≃L[ℝ] Momentum) {β : ℝ} (hβ : 0 < β) :
    Summable (fun m => gaussianWeight B β m * indexSize m) := by
  obtain ⟨b, hb, hbound⟩ := reciprocal_growth B
  exact gaussian_first_moment_summable
    (fun m => ‖reciprocalVector B (gridIndex.symm m)‖ ^ 2)
    hβ hb (fun m => by simpa only [gridIndex_symm_zero, gridIndex_symm_one] using hbound (gridIndex.symm m))

theorem gaussianCutoffBound (B : Momentum ≃L[ℝ] Momentum) {β : ℝ} (hβ : 0 < β)
    {M : ℝ} (hM : 0 ≤ M) (p : ℕ) :
    fejerError (gaussianWeight B β) M p ≤
      M * (∑' m, gaussianWeight B β m * indexSize m) / ((p : ℝ) + 1) :=
  fejerError_le_first_moment (gaussianWeight B β) hM (fun _ => (Real.exp_pos _).le)
    (gaussianWeight_summable B hβ) (gaussianWeight_first_moment B hβ) p

section WholeZone

variable {K : Type*} [PseudoMetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [IsProbabilityMeasure μ] {N : ℕ} (target : Fin N → Lp ℝ 2 μ)
  (B : Momentum ≃L[ℝ] Momentum) (k : K → Momentum)

/-- For any invertible planar reciprocal basis and compact zone, the full
and finite-source optima are attained and satisfy the explicit Gaussian bound. -/
theorem planar_gaussian_optima (hN : 0 < N) {c β M R : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hk : ∀ q, ‖k q‖ ≤ R)
    (hLip : ∀ q q', ‖k q - k q'‖ ≤ dist q q') (p : ℕ) :
    let S := sourceBall CellDensity M
    let Rms := fun V => fullBandRms μ (reciprocalVector B) c k target
      (effectiveDual (gaussianWeight B β) V)
    ∃ V ∈ S, ∃ W ∈ finiteSources dualCellCoeff S p,
      IsMinOn Rms S V ∧ IsMinOn Rms (finiteSources dualCellCoeff S p) W ∧
      0 ≤ Rms W - Rms V ∧ Rms W - Rms V ≤ fejerError (gaussianWeight B β) M p := by
  exact exists_best_fit_cell_smoothed_gap (reciprocalVector B) hc hR hM k hk hLip
    (reciprocal_finite_sublevels B) μ target hN (gaussianWeight B β)
    (fun _ => (Real.exp_pos _).le) (gaussianWeight_summable B hβ) p

end WholeZone

end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.reciprocal_finite_sublevels
#print axioms BlochApprox.Harmonics.gaussianWeight_summable
#print axioms BlochApprox.Harmonics.planar_gaussian_optima
