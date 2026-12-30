import BlochApprox.GeneralSharpness
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Intrinsic formulation in the metric space of ordered eigenvalue profiles. -/

open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal

noncomputable section
namespace BlochApprox.Harmonics.Many

local instance instProfileDistanceLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable (B : Momentum ≃L[ℝ] Momentum) {c M σ : ℝ}
    (hc : 0 < c) (hσ : 0 < σ) {N : ℕ}

abbrev ProfileSpace (N : ℕ) :=
  PiLp 2 (fun _ : Fin N => Lp ℝ 2 (brillouinMeasure B))

/-- The factor in the embedding makes the Hilbert distance an RMS over the bands. -/
def point (N : ℕ) (V : BoundedCellSource M) : ProfileSpace B N :=
  (Real.sqrt N)⁻¹ • profileVec B (target B hc hσ N V)

def fullSet (M : ℝ) (N : ℕ) : Set (ProfileSpace B N) :=
  range (point B hc hσ N (M := M))

def polynomialSet (M : ℝ) (N p : ℕ) : Set (ProfileSpace B N) :=
  point B hc hσ N '' boundedCutoff (M := M) p

theorem profile_distance (N : ℕ) (V W : BoundedCellSource M) :
    dist (point B hc hσ N V) (point B hc hσ N W) =
      firstZoneGaussianRms B c (target B hc hσ N V) hσ W := by
  rw [dist_comm, dist_eq_norm, point, point, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), rms_eq_norm B hc, div_eq_inv_mul]

private theorem nearest (hN : 0 < N) (p : ℕ) (V : BoundedCellSource M) :
    ∃ W ∈ boundedCutoff (M := M) p,
      dist (point B hc hσ N V) (point B hc hσ N W) = bestFit B hc hσ N V p ∧
      ∀ Z ∈ boundedCutoff (M := M) p,
        bestFit B hc hσ N V p ≤ dist (point B hc hσ N V) (point B hc hσ N Z) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (V.cap 0)
  obtain ⟨_,W,_,hw,_⟩ :=
    firstZone_gaussian_quadratic B c (target B hc hσ N V) hc hM hN hσ
  let f := firstZoneGaussianRms B c (target B hc hσ N V) hσ (M := M)
  have he : bestFit B hc hσ N V p = f (W p) := by
    apply IsLeast.csInf_eq
    exact ⟨mem_image_of_mem f (hw p).1, by rintro _ ⟨U,hU,rfl⟩; exact (hw p).2 hU⟩
  refine ⟨W p,(hw p).1,?_,?_⟩
  · rw [profile_distance,he]
  · intro Z hZ
    rw [profile_distance,he]
    exact (hw p).2 hZ

/-- The polynomial image is a subset of the full image.
The finite-distance proof is explicit because the real-valued Hausdorff
distance in mathlib has a special convention for infinite distances. -/
theorem hausdorff_eq (hM : 0 ≤ M) (hN : 0 < N) (p : ℕ) :
    Metric.hausdorffDist (fullSet B hc hσ M N) (polynomialSet B hc hσ M N p) =
      worstFit B hc hσ M N p := by
  let A := fullSet B hc hσ M N
  let D := polynomialSet B hc hσ M N p
  let r := worstFit B hc hσ M N p
  obtain ⟨V,_,_,_⟩ := firstZone_gaussian_quadratic B c (0 : Profile B N) hc hM hN hσ
  obtain ⟨W,hw,he,_⟩ := nearest B hc hσ hN p V
  have hr : 0 ≤ r := (dist_nonneg.trans_eq he).trans (chain B hc hσ hN V p).1
  have hd : D.Nonempty := ⟨_,mem_image_of_mem _ hw⟩
  have h₁ : ∀ x ∈ A, ∃ y ∈ D, dist x y ≤ r := by
    rintro _ ⟨U,rfl⟩
    obtain ⟨Z,hZ,hz,_⟩ := nearest B hc hσ hN p U
    exact ⟨_,mem_image_of_mem _ hZ,hz.trans_le (chain B hc hσ hN U p).1⟩
  have h₂ : ∀ y ∈ D, ∃ x ∈ A, dist y x ≤ r := by
    rintro _ ⟨Z,_,rfl⟩
    exact ⟨_,mem_range_self Z,by simpa only [dist_self] using hr⟩
  refine le_antisymm (Metric.hausdorffDist_le_of_mem_dist hr h₁ h₂) ?_
  have fin : EMetric.hausdorffEdist A D ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (EMetric.hausdorffEdist_le_of_mem_edist (r:=ENNReal.ofReal r) ?_ ?_)
    · intro x hx
      obtain ⟨y,hy,h⟩ := h₁ x hx
      exact ⟨y,hy,by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal h⟩
    · intro y hy
      obtain ⟨x,hx,h⟩ := h₂ y hy
      exact ⟨x,hx,by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal h⟩
  refine csSup_le ⟨_,mem_range_self V⟩ ?_
  rintro _ ⟨U,rfl⟩
  obtain ⟨_,_,_,hl⟩ := nearest B hc hσ hN p U
  refine le_trans ?_ (Metric.infDist_le_hausdorffDist_of_mem (mem_range_self U) fin)
  apply (Metric.le_infDist hd).mpr
  rintro _ ⟨Z,hZ,rfl⟩
  exact hl Z hZ

/-- Sharp Hausdorff rate for the images of nested Fourier classes. -/
theorem hausdorff_rate (hM : 0 < M) (hN : 0 < N) :
    IsTheta atTop
      (fun p => Metric.hausdorffDist (fullSet B hc hσ M N) (polynomialSet B hc hσ M N p))
      (fun p : ℕ => 1/(p:ℝ)^2) := by
  simp only [hausdorff_eq B hc hσ hM.le hN]
  exact (general_theta B hc hM hσ hN).1

end BlochApprox.Harmonics.Many

#print axioms BlochApprox.Harmonics.Many.hausdorff_eq
#print axioms BlochApprox.Harmonics.Many.hausdorff_rate
