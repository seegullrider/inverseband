import BlochApprox.QuadraticBound

/-! Optimal RMS errors for the first N ordered bands of a general lattice. -/

open MeasureTheory Set Filter Asymptotics
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section

namespace BlochApprox.Harmonics

local instance instManyBandsPositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instManyBandsLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

namespace Many

variable {M : ℝ} (B : Momentum ≃L[ℝ] Momentum) {c σ : ℝ}
  (hc : 0 < c) (hσ : 0 < σ) {N : ℕ}

abbrev Profile (N : ℕ) := Fin N → Lp ℝ 2 (brillouinMeasure B)

def band (U : BoundedCellSource M) (j : Fin N) (k : BrillouinZone B) : ℝ :=
  spectralBlochBand (reciprocalVector B) c k.val
    (boundedGaussian B (β := σ^2/2) (by positivity : 0 < σ^2/2) U).dual j

include hc in
theorem band_continuous (U : BoundedCellSource M) (j : Fin N) :
    Continuous (band B (c := c) hσ U j) := by
  let V := boundedGaussian B (β := σ^2/2) (by positivity : 0 < σ^2/2) U
  have hM : 0 ≤ M := (norm_nonneg _).trans (U.cap 0)
  obtain ⟨R, hR, hr⟩ := firstBrillouinZone_bounded B
  let k : BrillouinZone B → Momentum := Subtype.val
  have hk (q : BrillouinZone B) : ‖k q‖ ≤ R := hr q.val q.property
  have hLip (q q' : BrillouinZone B) : ‖k q - k q'‖ ≤ dist q q' :=
    (dist_eq_norm q.val q'.val).symm.le
  let D := (concreteBlochTrialData (reciprocalVector B) (M := M) hc hR k hk hLip N
    (reciprocal_finite_sublevels B)).toTrialData
  have he : band B (c := c) hσ U j = (D.profile V.dual j : BrillouinZone B → ℝ) := by
    funext x
    unfold band
    rw [spectralBlochBand_eq_full _ (reciprocal_finite_sublevels B) hc]
    exact (concreteBlochBand_eq_full (reciprocalVector B) hc hR hM k hk hLip N
      (reciprocal_finite_sublevels B) V.dual (V.dual_mem hM) j x).symm
  rw [he]
  exact (D.profile V.dual j).continuous

/-- The target consists of the first N bands of one admissible source. -/
def target (N : ℕ) (U : BoundedCellSource M) : Profile B N :=
  letI := brillouinMeasure_probability B
  fun j => ContinuousMap.toLp 2 (brillouinMeasure B) ℝ
    ⟨band B (c := c) hσ U j, band_continuous B hc hσ U j⟩

theorem rms_eq (N : ℕ) (V U : BoundedCellSource M) :
    firstZoneGaussianRms B c (target B hc hσ N V) hσ U =
    Real.sqrt (∑ j : Fin N, ∫ k, (band B (c := c) hσ U j k -
      band B (c := c) hσ V j k)^2 ∂brillouinMeasure B) / Real.sqrt N := by
  letI := brillouinMeasure_probability B
  unfold firstZoneGaussianRms firstZoneRms spectralBandRms spectralBandLoss
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  let f : C(BrillouinZone B, ℝ) :=
    ⟨band B (c := c) hσ V j, band_continuous B hc hσ V j⟩
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (brillouinMeasure B) f] with k hk
  change (_ - (ContinuousMap.toLp 2 (brillouinMeasure B) ℝ f) k)^2 = _
  rw [hk]
  rfl

theorem self (N : ℕ) (V : BoundedCellSource M) :
    firstZoneGaussianRms B c (target B hc hσ N V) hσ V = 0 := by
  rw [rms_eq]
  simp

/-- For the same two sources, the sum of squared errors can only grow
when more ordered bands are included. No spectral gap is needed. -/
theorem prefix_le {K : ℕ} (hK : 0 < K) (hKN : K ≤ N) (V U : BoundedCellSource M) :
    Real.sqrt K * firstZoneGaussianRms B c (target B hc hσ K V) hσ U ≤
    Real.sqrt N * firstZoneGaussianRms B c (target B hc hσ N V) hσ U := by
  have hN := lt_of_lt_of_le hK hKN
  rw [rms_eq B hc hσ K, rms_eq B hc hσ N, mul_div_cancel₀ _ (by positivity),
    mul_div_cancel₀ _ (by positivity)]
  apply Real.sqrt_le_sqrt
  let e := Fin.castLEEmb hKN
  have he (W : BoundedCellSource M) (j : Fin K) :
      band B (c := c) hσ W j = band B (c := c) hσ W (e j) := by
    unfold band
    rfl
  simp only [he]
  let f (j : Fin N) := ∫ k, (band B (c := c) hσ U j k -
    band B (c := c) hσ V j k)^2 ∂brillouinMeasure B
  change ∑ j : Fin K, f (e j) ≤ ∑ j : Fin N, f j
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => integral_nonneg (fun _ => sq_nonneg _))

theorem first_le (hN : 0 < N) (V U : BoundedCellSource M) :
    firstZoneGaussianRms B c (target B hc hσ 1 V) hσ U / Real.sqrt N ≤
      firstZoneGaussianRms B c (target B hc hσ N V) hσ U := by
  have h := prefix_le B hc hσ (K := 1) (by decide) hN V U
  rw [Nat.cast_one, Real.sqrt_one, one_mul] at h
  exact (div_le_iff₀' (by positivity)).mpr h

/-- Excess over the unrestricted minimum for an arbitrary target. -/
def excess (M : ℝ) (T : Profile B N) (p : ℕ) : ℝ :=
  let F := firstZoneGaussianRms B c T (M := M) hσ
  sInf (F '' boundedCutoff p) - sInf (F '' univ)

def bestFit (N : ℕ) (V : BoundedCellSource M) (p : ℕ) : ℝ :=
  sInf (firstZoneGaussianRms B c (target B hc hσ N V) hσ '' boundedCutoff (M := M) p)

def worstFit (M : ℝ) (N p : ℕ) : ℝ :=
  sSup (range fun V : BoundedCellSource M => bestFit B hc hσ N V p)

def worst (M : ℝ) (N p : ℕ) : ℝ := sSup (range fun T : Profile B N => excess B (c := c) hσ M T p)

def upper (M σ : ℝ) :=
  M * Real.pi^2 * SineKernel.momentNorm (gaussianWeight B (σ^2/2)) / 2

private theorem inf_eq {f : BoundedCellSource M → ℝ} {s : Set (BoundedCellSource M)}
    {a : BoundedCellSource M} (ha : a ∈ s) (hm : IsMinOn f s a) : sInf (f '' s) = f a := by
  apply IsLeast.csInf_eq
  exact ⟨mem_image_of_mem f ha, by rintro _ ⟨x,hx,rfl⟩; exact hm hx⟩

/-- For any number of bands, a single realizable target can fit exactly
at every cutoff. A positive lower bound must depend on the target. -/
theorem exact_all_cutoffs (hM : 0 ≤ M) (N : ℕ) :
    ∃ V : BoundedCellSource M, ∀ p : ℕ, bestFit B hc hσ N V p = 0 := by
  let V : BoundedCellSource M := ⟨fun _ => 0, measurable_const, fun _ => by simpa using hM⟩
  refine ⟨V, fun p => ?_⟩
  have hv : V ∈ boundedCutoff p := by
    intro m _
    simp [V, cellCoeff]
  have hm : IsMinOn (firstZoneGaussianRms B c (target B hc hσ N V) hσ) (boundedCutoff p) V := by
    intro W _
    change firstZoneGaussianRms B c (target B hc hσ N V) hσ V ≤ _
    rw [self]
    exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact (inf_eq hv hm).trans (self B hc hσ N V)

theorem bestFit_eq (N : ℕ) (V : BoundedCellSource M) (p : ℕ) :
    bestFit B hc hσ N V p = excess B (c := c) hσ M (target B hc hσ N V) p := by
  let T := target B hc hσ N V
  let F := firstZoneGaussianRms B c T (M := M) hσ
  have h0 : F V = 0 := self B hc hσ N V
  have hmin : IsMinOn F univ V := by
    intro W _
    change F V ≤ F W
    rw [h0]
    exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  change sInf (F '' boundedCutoff p) = sInf (F '' boundedCutoff p) - sInf (F '' univ)
  rw [inf_eq (mem_univ V) hmin, h0, sub_zero]

include hc in
theorem excess_le (hN : 0 < N) (hM : 0 ≤ M) (T : Profile B N) (p : ℕ) :
    excess B (c := c) hσ M T p ≤ upper B M σ / ((p:ℝ)+2)^2 := by
  obtain ⟨V,W,hv,hw,hg,_⟩ := firstZone_gaussian_quadratic B c T hc hM hN hσ
  unfold excess
  dsimp only
  rw [inf_eq (hw p).1 (hw p).2, inf_eq (mem_univ V) hv]
  refine (hg p).2.1.trans_eq ?_
  unfold upper
  rw [div_div]

theorem chain (hN : 0 < N) (V : BoundedCellSource M) (p : ℕ) :
    bestFit B hc hσ N V p ≤ worstFit B hc hσ M N p ∧
    worstFit B hc hσ M N p ≤ worst B (c := c) hσ M N p ∧
    worst B (c := c) hσ M N p ≤ upper B M σ / ((p:ℝ)+2)^2 := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (V.cap 0)
  have hub : upper B M σ / ((p:ℝ)+2)^2 ∈ upperBounds
      (range fun T : Profile B N => excess B (c := c) hσ M T p) := by
    rintro _ ⟨T,rfl⟩
    exact excess_le B hc hσ hN hM T p
  have hle (U : BoundedCellSource M) : bestFit B hc hσ N U p ≤ worst B (c := c) hσ M N p := by
    rw [bestFit_eq]
    exact le_csSup ⟨_,hub⟩ (mem_range_self _)
  have hfit : worst B (c := c) hσ M N p ∈ upperBounds
      (range fun U : BoundedCellSource M => bestFit B hc hσ N U p) := by
    rintro _ ⟨U,rfl⟩
    exact hle U
  exact ⟨le_csSup ⟨_,hfit⟩ (mem_range_self _), csSup_le ⟨_,mem_range_self V⟩
    (fun _ h => hfit h), csSup_le ⟨_,mem_range_self (target B hc hσ N V)⟩ (fun _ h => hub h)⟩

/-- A first-band lower bound for each polynomial gives a lower bound
for the distance to the entire N-band polynomial image. -/
theorem lift_lower (hN : 0 < N) (V : BoundedCellSource M) {a : ℝ}
    (hl : ∀ (p : ℕ) (U : BoundedCellSource M), U ∈ boundedCutoff p →
      a / ((p:ℝ)+1)^2 ≤ firstZoneGaussianRms B c (target B hc hσ 1 V) hσ U)
    (p : ℕ) :
    (a / Real.sqrt N) / ((p:ℝ)+1)^2 ≤ bestFit B hc hσ N V p := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (V.cap 0)
  obtain ⟨_,W,_,hw,_⟩ :=
    firstZone_gaussian_quadratic B c (target B hc hσ N V) hc hM hN hσ
  unfold bestFit
  rw [inf_eq (hw p).1 (hw p).2, div_right_comm]
  exact (div_le_div_of_nonneg_right (hl p _ (hw p).1) (Real.sqrt_nonneg _)).trans
    (first_le B hc hσ hN V (W p))

private theorem theta {f : ℕ → ℝ} {c C : ℝ} (hc : 0 < c)
    (h : ∀ p : ℕ, c/((p:ℝ)+1)^2 ≤ f p ∧ f p ≤ C/((p:ℝ)+2)^2) :
    IsTheta atTop f (fun p => 1/(p:ℝ)^2) := by
  have hp (p : ℕ) : 0 ≤ f p := (by positivity : 0 ≤ c/((p:ℝ)+1)^2).trans (h p).1
  have hC : 0 ≤ C := by
    have hh := (hp 0).trans (h 0).2
    norm_num at hh
    linarith
  constructor
  · refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with p hp'
    have hn : (1:ℝ) ≤ p := by exact_mod_cast hp'
    rw [Real.norm_of_nonneg (hp p), Real.norm_of_nonneg (by positivity), ← mul_div_assoc, mul_one]
    exact (h p).2.trans (div_le_div_of_nonneg_left hC (by positivity) (by nlinarith))
  · refine isBigO_iff.mpr ⟨4/c, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with p hp'
    have hn : (1:ℝ) ≤ p := by exact_mod_cast hp'
    rw [Real.norm_of_nonneg (hp p), Real.norm_of_nonneg (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h p).1 (by positivity : 0 ≤ 4/c))
    have he : ((p:ℝ)+1)^2 ≤ 4*(p:ℝ)^2 := by nlinarith
    rw [← mul_div_assoc, div_mul_cancel₀ _ hc.ne']
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)

theorem lift_theta (hN : 0 < N) (V : BoundedCellSource M) {a : ℝ}
    (ha : 0 < a)
    (hl : ∀ (p : ℕ) (U : BoundedCellSource M), U ∈ boundedCutoff p →
      a / ((p:ℝ)+1)^2 ≤ firstZoneGaussianRms B c (target B hc hσ 1 V) hσ U) :
    IsTheta atTop (bestFit B hc hσ N V) (fun p => 1/(p:ℝ)^2) ∧
    IsTheta atTop (worstFit B hc hσ M N) (fun p => 1/(p:ℝ)^2) ∧
    IsTheta atTop (worst B (c := c) hσ M N) (fun p => 1/(p:ℝ)^2) := by
  have h₁ := lift_lower B hc hσ hN V hl
  have h₂ := chain B hc hσ hN V
  have hp : 0 < a / Real.sqrt N := by positivity
  exact ⟨theta hp (C := upper B M σ) (fun p =>
    ⟨h₁ p, (h₂ p).1.trans ((h₂ p).2.1.trans (h₂ p).2.2)⟩),
    theta hp (C := upper B M σ) (fun p =>
    ⟨(h₁ p).trans (h₂ p).1, (h₂ p).2.1.trans (h₂ p).2.2⟩),
    theta hp (C := upper B M σ) (fun p =>
    ⟨(h₁ p).trans ((h₂ p).1.trans (h₂ p).2.1), (h₂ p).2.2⟩)⟩

end Many
end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.Many.prefix_le
#print axioms BlochApprox.Harmonics.Many.first_le
#print axioms BlochApprox.Harmonics.Many.lift_lower
#print axioms BlochApprox.Harmonics.Many.lift_theta
#print axioms BlochApprox.Harmonics.Many.exact_all_cutoffs
