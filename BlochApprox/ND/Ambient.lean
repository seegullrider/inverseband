import BlochApprox.ND.ImageDistance
import BlochApprox.ND.Sharp

/-! Convergence for arbitrary L² data and sharp rates in the ambient space. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

open Metric Asymptotics

local instance ambient_two : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩

variable [NeZero d] (B : BasisD d) {O : Set (Mom d)} {N : ℕ} {G : Signal d} {G' : Fin d → Signal d}
    (hc : 0 < c) (hM : 0 < M) (hG : Smooth1 G G') (ho : O ⊆ zone B) (hN : 0 < N)

private theorem compact_zero {X : Type*} [MetricSpace X] {S : Set X} {x : X}
    (hs : IsCompact S) (hn : S.Nonempty) : x ∈ S ↔ infDist x S = 0 :=
  hs.isClosed.mem_iff_infDist_zero hn

include hc hM hG ho hN

theorem uniform_upper :
    ∃ C > 0, ∀ (T : Profile O N) (p : ℕ),
      0 ≤ excess B hc ho G M p T ∧ excess B hc ho G M p T ≤ C / ((p:ℝ)+2)^2 := by
  obtain ⟨C,hC,h⟩ := first_order_upper B hc hM hG hN
  refine ⟨C,hC,fun T p => ?_⟩
  have hd := limited_nonempty B hc ho G hM.le N p
  refine ⟨sub_nonneg.mpr (infDist_le_infDist_of_subset (limited_subset B hc ho G p) hd),?_⟩
  obtain ⟨V,hV,he⟩ := full_attained B hc ho G hM.le hN T
  obtain ⟨U,hU,hp,hu⟩ := h p V hV
  have hl : point B hc ho N G U ∈ limited B hc ho N G M p := ⟨_,⟨hU,hp⟩,rfl⟩
  rw [excess,sub_le_iff_le_add',he]
  refine (infDist_le_dist_of_mem hl).trans ((dist_triangle T (point B hc ho N G V) _).trans
    (add_le_add_left ?_ _))
  rw [dist_comm,dist_eq_rms]
  exact hu O ho

theorem error_limit (T : Profile O N) :
    Tendsto (fun p => infDist T (limited B hc ho N G M p)) atTop
      (𝓝 (infDist T (full B hc ho N G M))) := by
  obtain ⟨C,_,h⟩ := uniform_upper B hc hM hG ho hN
  have hl : Tendsto (fun p : ℕ => C / ((p:ℝ)+2)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop))
  have he : Tendsto (fun p => excess B hc ho G M p T) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun p => (h T p).1) (fun p => (h T p).2)
  simpa only [excess,sub_add_cancel,zero_add] using he.add_const (infDist T (full B hc ho N G M))

theorem tendsto_zero_iff (T : Profile O N) :
    Tendsto (fun p => infDist T (limited B hc ho N G M p)) atTop (𝓝 0) ↔
      T ∈ full B hc ho N G M := by
  have hl := error_limit B hc hM hG ho hN T
  rw [compact_zero (full_compact B hc ho G hM.le hN)
    (full_nonempty B hc ho G hM.le N)]
  exact ⟨fun h => tendsto_nhds_unique hl h,fun h => by rwa [h] at hl⟩

theorem sharp_hausdorff (hn : ¬Flat G) (hg : (∫ x, G x) = 1)
    (hO : MeasurableSet O) (hp : 0 < volume O) :
    IsTheta atTop (fun p => hausdorffDist (full B hc ho N G M) (limited B hc ho N G M p))
      (fun p : ℕ => 1/(p:ℝ)^2) := by
  obtain ⟨_,_,_,_,h⟩ := sharp_rate B hc hM hG hn hg hO ho hp zero_lt_one
  simp_rw [hausdorff_eq B hc ho G hM.le hN]
  exact (h N hN).2.1

theorem sharp_excess (hn : ¬Flat G) (hg : (∫ x, G x) = 1)
    (hO : MeasurableSet O) (hp : 0 < volume O) :
    IsTheta atTop (fun p => sSup (range (excess B hc ho (N := N) G M p)))
      (fun p : ℕ => 1/(p:ℝ)^2) := by
  obtain ⟨_,_,_,_,h⟩ := sharp_rate B hc hM hG hn hg hO ho hp zero_lt_one
  simp_rw [excess_eq B hc ho G hM.le hN]
  exact (h N hN).2.1

end BlochApprox.ND
