import BlochApprox.TargetEquivalence

/-! The limit of the best L² approximation error for an individual profile. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section
namespace BlochApprox.Harmonics.Many

variable (B : Momentum ≃L[ℝ] Momentum) {c M σ : ℝ}
    (hc : 0 < c) (hσ : 0 < σ) {N : ℕ}

/-- Distance to the image of the Fourier class of order p. -/
def errorAt (M : ℝ) (T : Profile B N) (p : ℕ) :=
  sInf (firstZoneGaussianRms B c T (M := M) hσ '' boundedCutoff p)

include hc in
theorem error_limit (hM : 0 ≤ M) (hN : 0 < N) (T : Profile B N) :
    ∃ V : BoundedCellSource M,
      IsMinOn (firstZoneGaussianRms B c T hσ) univ V ∧
      Antitone (errorAt B (c:=c) hσ M T) ∧
      Tendsto (errorAt B (c:=c) hσ M T) atTop (𝓝 (firstZoneGaussianRms B c T hσ V)) := by
  obtain ⟨V,W,hv,hw,_,hmono,ht⟩ := firstZone_gaussian_quadratic B c T hc hM hN hσ
  have he : errorAt B (c:=c) hσ M T = fun p => firstZoneGaussianRms B c T hσ (W p) := by
    funext p
    apply IsLeast.csInf_eq
    exact ⟨mem_image_of_mem _ (hw p).1,by rintro _ ⟨U,hU,rfl⟩; exact (hw p).2 hU⟩
  rw [he]
  exact ⟨V,hv,hmono,ht⟩

/-- Vanishing error characterizes the full image in L². -/
theorem tendsto_zero_iff (hM : 0 ≤ M) (hN : 0 < N) (T : Profile B N) :
    Tendsto (errorAt B (c:=c) hσ M T) atTop (𝓝 0) ↔
      ∃ V : BoundedCellSource M, target B hc hσ N V = T := by
  obtain ⟨V,hv,_,ht⟩ := error_limit B hc hσ hM hN T
  have hp : 0 < Real.sqrt (N:ℝ) := by positivity
  constructor
  · intro hz
    have he := tendsto_nhds_unique ht hz
    rw [rms_eq_norm B hc,div_eq_zero_iff] at he
    have h := sub_eq_zero.mp (norm_eq_zero.mp (he.resolve_right hp.ne'))
    exact ⟨V,(WithLp.equiv 2 (Profile B N)).symm.injective h⟩
  · rintro ⟨W,rfl⟩
    have hi : firstZoneGaussianRms B c (target B hc hσ N W) hσ V ≤
        firstZoneGaussianRms B c (target B hc hσ N W) hσ W := hv (mem_univ W)
    rw [self] at hi
    have he := le_antisymm hi (by rw [rms_eq_norm B hc]; exact div_nonneg (norm_nonneg _) hp.le)
    rwa [he] at ht

end BlochApprox.Harmonics.Many

#print axioms BlochApprox.Harmonics.Many.error_limit
#print axioms BlochApprox.Harmonics.Many.tendsto_zero_iff
