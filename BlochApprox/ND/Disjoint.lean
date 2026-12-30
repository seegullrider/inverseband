import BlochApprox.ND.Overlap

/-! Three disjoint translates inside an arbitrary measurable window. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

def moved (P : Set (Mom d)) (a : Mom d) := (fun k => k+a) '' P

theorem moved_volume (P : Set (Mom d)) (a : Mom d) : volume (moved P a) = volume P := by
  rw [← measure_preimage_add_right volume a,moved,preimage_image_eq _ (add_left_injective a)]

theorem moved_compact {P : Set (Mom d)} (hP : IsCompact P) (a : Mom d) :
    IsCompact (moved P a) := hP.image (continuous_id.add continuous_const)

theorem small_patch {P : Set (Mom d)} (hP : IsCompact P) (hp : 0 < volume P)
    {a : Mom d} (ha : a ≠ 0) :
    ∃ T ⊆ P, IsCompact T ∧ 0 < volume T ∧ Disjoint (moved T a) (moved T (-a)) ∧
      Disjoint T (moved T a ∪ moved T (-a)) := by
  have ha' := norm_pos_iff.mpr ha
  let r := ‖a‖/3
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨s,_,hs,h⟩ := hP.finite_cover_balls hr
  obtain ⟨x,hx⟩ : ∃ x, 0 < volume (P ∩ Metric.closedBall x r) := by
    by_contra! hh
    have h₁ : P ⊆ ⋃ x ∈ s, P ∩ Metric.closedBall x r := by
      intro y hy
      obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (h hy)
      exact mem_iUnion₂.mpr ⟨x,hx,hy,Metric.ball_subset_closedBall hxy⟩
    exact hp.ne' (measure_mono_null h₁ ((measure_biUnion_null_iff hs.countable).mpr
      (fun x _ => nonpos_iff_eq_zero.mp (hh x))))
  let T := P ∩ Metric.closedBall x r
  have hd (u v : Mom d) (hu : u ∈ T) (hv : v ∈ T) : dist u v < ‖a‖ := by
    have e := dist_triangle u x v
    have hu' := Metric.mem_closedBall.mp hu.2
    have hv' := Metric.mem_closedBall.mp hv.2
    rw [dist_comm x v] at e
    unfold r at hu' hv'
    linarith
  refine ⟨T,inter_subset_left,hP.inter_right Metric.isClosed_closedBall,hx,?_,?_⟩
  · rw [disjoint_left]
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    have he' : v = u + a + a := by
      change v + -a = u+a at he
      rw [← sub_eq_add_neg] at he
      exact (sub_eq_iff_eq_add.mp he)
    have hh := hd v u hv hu
    rw [he',add_assoc,dist_self_add_left,← two_smul ℝ a,norm_smul,Real.norm_ofNat] at hh
    linarith
  · rw [disjoint_left]
    rintro u hu (⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩)
    · exact (hd _ _ hu hv).ne (dist_self_add_left _ _)
    · exact (hd _ _ hu hv).ne ((dist_self_add_left _ _).trans (norm_neg _))

theorem disjoint_patches [NeZero d] (B : BasisD d) {F : Set (Mom d)}
    (hF : IsCompact F) (hf : 0 < volume F) :
    ∃ (P : Set (Mom d)) (a : Mom d), IsCompact P ∧ 0 < volume P ∧
      (∀ j : GridD d, j ≠ 0 → ⟪freq B j,a⟫_ℝ ≠ 0) ∧
      (∀ k ∈ P, k ∈ F ∧ k+a ∈ F ∧ k+(-a) ∈ F) ∧
      Disjoint (moved P a) (moved P (-a)) ∧ Disjoint P (moved P a ∪ moved P (-a)) := by
  obtain ⟨Q,a,hQ,hq,ha,h⟩ := patches B hF hf
  have hne : a ≠ 0 := by
    have hj : (fun _ : Fin d => (1:ℤ)) ≠ 0 := by
      intro he
      exact one_ne_zero (congrFun he 0)
    intro e
    exact ha _ hj (by rw [e,inner_zero_right])
  obtain ⟨P,hs,hP,hp,h₁,h₂⟩ := small_patch hQ hq hne
  exact ⟨P,a,hP,hp,ha,fun k hk => h k (hs hk),h₁,h₂⟩

end BlochApprox.ND
