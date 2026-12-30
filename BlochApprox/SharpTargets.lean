import BlochApprox.GeneralSharpness

/-! Infinitely many distinct realizable targets witness the sharp rate,
including targets with arbitrarily small mean first-band deficit. -/

open MeasureTheory Set Filter Asymptotics
open scoped Topology

noncomputable section
namespace BlochApprox.Harmonics.Many

open Response

variable (B : Momentum ≃L[ℝ] Momentum) {c M σ : ℝ} (hc : 0 < c)
    (hM : 0 < M) (hσ : 0 < σ) {N : ℕ}

/-- The average deficit relative to the first band of the constant cap. -/
def contrast (c M : ℝ) (hN : 0 < N) (T : Profile B N) :=
  ∫ k : BrillouinZone B, c*‖k.val‖^2 + M - T ⟨0,hN⟩ k ∂brillouinMeasure B

theorem contrast_eq (hN : 0 < N) (V : BoundedCellSource M) :
    contrast B c M hN (target B hc hσ N V) = avg B c 1 hσ univ V := by
  letI := brillouinMeasure_probability B
  let f : C(BrillouinZone B, ℝ) :=
    ⟨band B (c := c) hσ V (⟨0,hN⟩ : Fin N),band_continuous B hc hσ V ⟨0,hN⟩⟩
  have he : band B (c := c) hσ V (0:Fin 1) = (f : BrillouinZone B → ℝ) := by
    unfold f band
    rfl
  unfold contrast avg meanOn
  rw [setIntegral_univ,measureReal_univ_eq_one,div_one]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (brillouinMeasure B) f] with k hk
  unfold loss
  rw [div_one,he]
  change _ - (ContinuousMap.toLp 2 (brillouinMeasure B) ℝ f) k = _
  rw [hk]

include hc hM hσ in
theorem arbitrarily_small_contrast (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : BoundedCellSource M, 0 < contrast B c M hN (target B hc hσ N V) ∧
      contrast B c M hN (target B hc hσ N V) < ε ∧
      IsTheta atTop (bestFit B hc hσ N V) (fun p => 1/(p:ℝ)^2) := by
  letI := brillouinMeasure_probability B
  obtain ⟨G,hG,hx⟩ := size_perturb B hσ hM
  have hg : 0 < G := by linarith
  obtain ⟨V,_,hm,hm',_,hv⟩ := general_sandwich B hc hM hσ (div_pos hε hg)
  have h (k) := loss_bounds B hc zero_lt_one hσ V k ((hx 1 zero_lt_one).1 V)
  have hp : 0 < (brillouinMeasure B).real univ := by rw [measureReal_univ_eq_one]; exact zero_lt_one
  have hf := continuous_loss B 1 hc hσ V
  have hl := le_mean MeasurableSet.univ hp hf (fun k _ => (h k).1)
  have hr := mean_le MeasurableSet.univ hp hf (fun k _ => (h k).2)
  rw [div_one] at hl hr
  refine ⟨V,?_,?_,(hv N hN).2.1⟩
  · rw [contrast_eq]; exact hm.trans_le hl
  · rw [contrast_eq]; exact hr.trans_lt ((lt_div_iff₀' hg).mp hm')

include hc hM hσ in
theorem infinitely_many_targets (hN : 0 < N) :
    Set.Infinite {T : Profile B N | ∃ V : BoundedCellSource M,
      T = target B hc hσ N V ∧
      IsTheta atTop (bestFit B hc hσ N V) (fun p => 1/(p:ℝ)^2)} := by
  classical
  intro hfin
  let f := contrast B c M hN
  have hf := hfin.inter_of_left {T | 0 < f T}
  obtain ⟨V,hV,_,hr⟩ := arbitrarily_small_contrast B hc hM hσ hN zero_lt_one
  have hne : hf.toFinset.Nonempty :=
    ⟨target B hc hσ N V,hf.mem_toFinset.mpr ⟨⟨V,rfl,hr⟩,hV⟩⟩
  obtain ⟨T,hT,hmin⟩ := hf.toFinset.exists_min_image f hne
  rw [hf.mem_toFinset] at hT
  obtain ⟨W,hW,hlt,hw⟩ := arbitrarily_small_contrast B hc hM hσ hN (show 0 < f T from hT.2)
  exact (not_le.mpr hlt) (hmin (target B hc hσ N W) (hf.mem_toFinset.mpr ⟨⟨W,rfl,hw⟩,hW⟩))

end BlochApprox.Harmonics.Many

#print axioms BlochApprox.Harmonics.Many.arbitrarily_small_contrast
#print axioms BlochApprox.Harmonics.Many.infinitely_many_targets
