import BlochApprox.ND.Profiles
import BlochApprox.ND.BoundedImages
import BlochApprox.ND.NestedSets

/-! Exact identities and attainment for all continuous kernels. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

open Metric

local instance profile_two_img : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩

variable [NeZero d] (B : BasisD d) {O : Set (Mom d)} (hc : 0 < c) (ho : O ⊆ zone B)
    {N : ℕ} (G : Signal d)

theorem limited_subset (p : ℕ) :
    limited B hc ho N G M p ⊆ full B hc ho N G M :=
  image_mono (fun _ h => h.1)

theorem limited_nonempty (hM : 0 ≤ M) (N p : ℕ) :
    (limited B hc ho N G M p).Nonempty := by
  have h₀ : Admissible M (fun _ : ND.Cell d => 0) :=
    ⟨measurable_const,by intro x; simpa using hM⟩
  have hz : Cutoff p (fun _ : ND.Cell d => 0) := by intro j _; simp [coeff]
  exact ⟨_,⟨_,⟨h₀,hz⟩,rfl⟩⟩

theorem full_nonempty (hM : 0 ≤ M) (N : ℕ) : (full B hc ho N G M).Nonempty :=
  (limited_nonempty B hc ho G hM N 0).mono (limited_subset B hc ho G 0)

theorem full_compact (hM : 0 ≤ M) (hN : 0 < N) : IsCompact (full B hc ho N G M) := by
  have hs := field_compact G hM (S := {V | Admissible M V}) (fun _ h => h) (charges_compact d hM)
  have ht := hs.image_of_continuousOn (profiles_continuous B hc ho N G hN)
  rw [image_image] at ht
  exact ht

theorem limited_compact (hM : 0 ≤ M) (hN : 0 < N) (p : ℕ) :
    IsCompact (limited B hc ho N G M p) := by
  have hs := field_compact G hM (S := {V | Admissible M V ∧ Cutoff p V})
    (fun _ h => h.1) (charges_cutoff p hM)
  have ht := hs.image_of_continuousOn (profiles_continuous B hc ho N G hN)
  rw [image_image] at ht
  exact ht

/-- A genuine best fit exists in the finite class for every ambient target. -/
theorem limited_attained (hM : 0 ≤ M) (hN : 0 < N) (p : ℕ) (T : Profile O N) :
    ∃ U, Admissible M U ∧ Cutoff p U ∧
      infDist T (limited B hc ho N G M p) = dist T (point B hc ho N G U) := by
  obtain ⟨_,⟨U,⟨hu,hp⟩,rfl⟩,he⟩ := (limited_compact B hc ho G hM hN p).exists_infDist_eq_dist
    (limited_nonempty B hc ho G hM N p) T
  exact ⟨U,hu,hp,he⟩

theorem full_attained (hM : 0 ≤ M) (hN : 0 < N) (T : Profile O N) :
    ∃ V, Admissible M V ∧ infDist T (full B hc ho N G M) = dist T (point B hc ho N G V) := by
  obtain ⟨_,⟨V,hv,rfl⟩,he⟩ := (full_compact B hc ho G hM hN).exists_infDist_eq_dist
    (full_nonempty B hc ho G hM N) T
  exact ⟨V,hv,he⟩

theorem best_eq (hM : 0 ≤ M) (N : ℕ) (V : ND.Cell d → ℝ) (p : ℕ) :
    best B c G M O N V p = infDist (point B hc ho N G V) (limited B hc ho N G M p) := by
  have hd := limited_nonempty B hc ho G hM N p
  obtain ⟨_,U,hu,_⟩ := hd
  apply le_antisymm
  · apply (le_infDist (limited_nonempty B hc ho G hM N p)).mpr
    rintro _ ⟨W,⟨hw,hp⟩,rfl⟩
    rw [dist_comm,dist_eq_rms]
    exact fit_le B hw hp
  · apply le_fit B ⟨U,hu⟩
    intro W hw hp
    rw [← dist_eq_rms B hc ho,dist_comm]
    exact infDist_le_dist_of_mem ⟨_,⟨hw,hp⟩,rfl⟩

theorem hausdorff_eq (hM : 0 ≤ M) (hN : 0 < N) (p : ℕ) :
    hausdorffDist (full B hc ho N G M) (limited B hc ho N G M p) =
      worst B c G M O N p := by
  rw [nested_hausdorff (full_compact B hc ho G hM hN).isBounded
    (limited_nonempty B hc ho G hM N p) (limited_subset B hc ho G p),full,image_image]
  simp_rw [← best_eq B hc ho G hM N]
  rfl

def excess (M : ℝ) (p : ℕ) (T : Profile O N) :=
  infDist T (limited B hc ho N G M p) - infDist T (full B hc ho N G M)

theorem excess_eq (hM : 0 ≤ M) (hN : 0 < N) (p : ℕ) :
    sSup (range (excess B hc ho (N := N) G M p)) = worst B c G M O N p :=
  (nested_excess (full_compact B hc ho G hM hN).isBounded
    (limited_nonempty B hc ho G hM N p) (limited_subset B hc ho G p)).trans
    (hausdorff_eq B hc ho G hM hN p)

end BlochApprox.ND
