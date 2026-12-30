import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Distance functions of nested subsets in a metric space. -/

open Set Metric

noncomputable section
namespace BlochApprox.ND

variable {X : Type*} [MetricSpace X] {A D : Set X}

theorem nested_gap (ha : Bornology.IsBounded A) (hd : D.Nonempty) (hs : D ⊆ A) (x : X) :
    0 ≤ infDist x D - infDist x A ∧
    infDist x D - infDist x A ≤ hausdorffDist A D := by
  have hf := hausdorffEdist_ne_top_of_nonempty_of_bounded (hd.mono hs) hd ha (ha.subset hs)
  exact ⟨sub_nonneg.mpr (infDist_le_infDist_of_subset hs hd),sub_le_iff_le_add'.mpr
    (infDist_le_infDist_add_hausdorffDist hf)⟩

theorem nested_hausdorff (ha : Bornology.IsBounded A) (hd : D.Nonempty) (hs : D ⊆ A) :
    hausdorffDist A D = sSup ((fun x => infDist x D) '' A) := by
  have h := hd.mono hs
  have hf := hausdorffEdist_ne_top_of_nonempty_of_bounded h hd ha (ha.subset hs)
  have hu : ∀ r ∈ (fun x => infDist x D) '' A, r ≤ hausdorffDist A D := by
    rintro _ ⟨x,hx,rfl⟩
    exact infDist_le_hausdorffDist_of_mem hx hf
  have hl (x : X) (hx : x ∈ A) : infDist x D ≤ sSup ((fun x => infDist x D) '' A) :=
    le_csSup ⟨_,hu⟩ ⟨x,hx,rfl⟩
  obtain ⟨x,hx⟩ := h
  have hp := infDist_nonneg.trans (hl x hx)
  refine le_antisymm (hausdorffDist_le_of_infDist hp hl ?_) (csSup_le ⟨_,⟨x,hx,rfl⟩⟩ hu)
  intro y hy
  rwa [infDist_zero_of_mem (hs hy)]

theorem nested_excess (ha : Bornology.IsBounded A) (hd : D.Nonempty) (hs : D ⊆ A) :
    sSup (range (fun x => infDist x D - infDist x A)) = hausdorffDist A D := by
  have h := hd.mono hs
  have hu : ∀ r ∈ range (fun x => infDist x D - infDist x A), r ≤ hausdorffDist A D := by
    rintro _ ⟨x,rfl⟩
    exact (nested_gap ha hd hs x).2
  obtain ⟨x,hx⟩ := h
  refine le_antisymm (csSup_le ⟨_,mem_range_self x⟩ hu) ?_
  rw [nested_hausdorff ha hd hs]
  refine csSup_le ⟨_,⟨x,hx,rfl⟩⟩ ?_
  rintro _ ⟨y,hy,rfl⟩
  exact le_csSup ⟨_,hu⟩ ⟨y,by simp [infDist_zero_of_mem hy]⟩

end BlochApprox.ND
