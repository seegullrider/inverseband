import BlochApprox.ManyBands

/-! For every physical model and every cutoff, the largest excess over arbitrary
targets is exactly the worst absolute RMS on realizable targets. -/

open MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section

namespace BlochApprox.Harmonics

local instance instTargetEquivalencePositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instTargetEquivalenceLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

namespace Many

variable {M : ℝ} (B : Momentum ≃L[ℝ] Momentum) {c σ : ℝ}
  (hc : 0 < c) (hσ : 0 < σ) {N : ℕ}

/-- Equip an N-band target with the Euclidean sum of its component L² norms. -/
def profileVec (T : Profile B N) :
    PiLp 2 (fun _ : Fin N => Lp ℝ 2 (brillouinMeasure B)) :=
  (WithLp.equiv 2 (Profile B N)).symm T

theorem rms_eq_norm (T : Profile B N) (U : BoundedCellSource M) :
    firstZoneGaussianRms B c T hσ U =
      ‖profileVec B (target B hc hσ N U) - profileVec B T‖ / Real.sqrt N := by
  letI := brillouinMeasure_probability B
  unfold firstZoneGaussianRms firstZoneRms spectralBandRms spectralBandLoss
  rw [PiLp.norm_eq_of_L2]
  congr 2
  refine Finset.sum_congr rfl (fun i _ => ?_)
  let f : C(BrillouinZone B, ℝ) :=
    ⟨band B (c := c) hσ U i, band_continuous B hc hσ U i⟩
  let err := ContinuousMap.toLp 2 (brillouinMeasure B) ℝ f - T i
  change (∫ k, (f k - T i k)^2 ∂brillouinMeasure B) = ‖err‖ ^ 2
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 2 (brillouinMeasure B) ℝ f) (T i),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (brillouinMeasure B) f] with k hsub hval
  change err k = _ at hsub
  rw [hsub, Pi.sub_apply, hval]
  simp [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, pow_two]

theorem rms_triangle (T : Profile B N) (U V : BoundedCellSource M) :
    firstZoneGaussianRms B c T hσ U ≤
      firstZoneGaussianRms B c (target B hc hσ N V) hσ U +
      firstZoneGaussianRms B c T hσ V := by
  rw [rms_eq_norm B hc, rms_eq_norm B hc, rms_eq_norm B hc, ← add_div]
  exact div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub ..)
    (Real.sqrt_nonneg _)

private theorem inf_eq_minimum {F : BoundedCellSource M → ℝ}
    {s : Set (BoundedCellSource M)} {V : BoundedCellSource M}
    (hv : V ∈ s) (hm : IsMinOn F s V) : sInf (F '' s) = F V := by
  apply IsLeast.csInf_eq
  exact ⟨mem_image_of_mem F hv, by rintro _ ⟨W,hw,rfl⟩; exact hm hw⟩

/-- Each unrestricted optimizer provides a realizable target that dominates
the excess for T simultaneously at all cutoffs. -/
theorem excess_le_bestFit (hN : 0 < N) (T : Profile B N) (V : BoundedCellSource M)
    (hv : IsMinOn (firstZoneGaussianRms B c T (M := M) hσ) univ V) (p : ℕ) :
    excess B (c := c) hσ M T p ≤ bestFit B hc hσ N V p := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (V.cap 0)
  obtain ⟨_,W,_,hw,_⟩ := firstZone_gaussian_quadratic B c T hc hM hN hσ
  obtain ⟨_,Z,_,hz,_⟩ :=
    firstZone_gaussian_quadratic B c (target B hc hσ N V) hc hM hN hσ
  unfold excess bestFit
  dsimp only
  rw [inf_eq_minimum (hw p).1 (hw p).2, inf_eq_minimum (mem_univ V) hv,
    inf_eq_minimum (hz p).1 (hz p).2, sub_le_iff_le_add]
  exact le_trans ((hw p).2 (hz p).1) (rms_triangle B hc hσ T (Z p) V)

/-- Sharp worst-case questions over arbitrary L² profiles reduce, without
any factor or change of cutoff, to the class of realizable profiles. -/
theorem worst_eq_worstFit (hM : 0 ≤ M) (hN : 0 < N) (p : ℕ) :
    worst B (c := c) hσ M N p = worstFit B hc hσ M N p := by
  obtain ⟨V,_,_,_⟩ := firstZone_gaussian_quadratic B c (0 : Profile B N) hc hM hN hσ
  apply le_antisymm _ (chain B hc hσ hN V p).2.1
  refine csSup_le ⟨_,mem_range_self (0 : Profile B N)⟩ ?_
  rintro _ ⟨T,rfl⟩
  obtain ⟨U,_,hu,_⟩ := firstZone_gaussian_quadratic B c T hc hM hN hσ
  exact (excess_le_bestFit B hc hσ hN T U hu p).trans (chain B hc hσ hN U p).1

/-- Taking the two distances separately preserves the comparison. -/
theorem bestFit_prefix_le {K : ℕ} (hK : 0 < K) (hKN : K ≤ N)
    (V : BoundedCellSource M) (p : ℕ) :
    Real.sqrt K * bestFit B hc hσ K V p ≤ Real.sqrt N * bestFit B hc hσ N V p := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (V.cap 0)
  have hN := lt_of_lt_of_le hK hKN
  obtain ⟨_,W,_,hw,_⟩ :=
    firstZone_gaussian_quadratic B c (target B hc hσ K V) hc hM hK hσ
  obtain ⟨_,Z,_,hz,_⟩ :=
    firstZone_gaussian_quadratic B c (target B hc hσ N V) hc hM hN hσ
  unfold bestFit
  rw [inf_eq_minimum (hw p).1 (hw p).2, inf_eq_minimum (hz p).1 (hz p).2]
  exact (mul_le_mul_of_nonneg_left ((hw p).2 (hz p).1) (Real.sqrt_nonneg _)).trans
    (prefix_le B hc hσ hK hKN V (Z p))

include hc in
/-- At each cutoff the worst excess times the square root of the number
of bands is nondecreasing, even though the target spaces change. -/
theorem worst_prefix_le {K : ℕ} (hM : 0 ≤ M) (hK : 0 < K) (hKN : K ≤ N) (p : ℕ) :
    Real.sqrt K * worst B (c := c) hσ M K p ≤ Real.sqrt N * worst B (c := c) hσ M N p := by
  have hN := lt_of_lt_of_le hK hKN
  rw [worst_eq_worstFit B hc hσ hM hK, worst_eq_worstFit B hc hσ hM hN]
  obtain ⟨V,_,_,_⟩ := firstZone_gaussian_quadratic B c (0 : Profile B K) hc hM hK hσ
  apply (le_div_iff₀' (by positivity : 0 < Real.sqrt K)).mp
  refine csSup_le ⟨_,mem_range_self V⟩ ?_
  rintro _ ⟨U,rfl⟩
  exact (le_div_iff₀' (by positivity)).mpr
    ((bestFit_prefix_le B hc hσ hK hKN U p).trans
      (mul_le_mul_of_nonneg_left (chain B hc hσ hN U p).1 (Real.sqrt_nonneg _)))

end Many
end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.Many.rms_eq_norm
#print axioms BlochApprox.Harmonics.Many.excess_le_bestFit
#print axioms BlochApprox.Harmonics.Many.worst_eq_worstFit
#print axioms BlochApprox.Harmonics.Many.bestFit_prefix_le
#print axioms BlochApprox.Harmonics.Many.worst_prefix_le
