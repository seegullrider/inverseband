import BlochApprox.ND.Ambient
import BlochApprox.ND.Exact

/-! Sharp attainable profiles accumulate at the constant-source profile. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

open Metric Asymptotics

local instance infinite_two : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩

variable [NeZero d] (B : BasisD d) {O : Set (Mom d)} {N : ℕ} {G : Signal d} {G' : Fin d → Signal d}
    (hc : 0 < c) (hM : 0 < M) (hG : Smooth1 G G') (ho : O ⊆ zone B) (hN : 0 < N)
    (hn : ¬Flat G) (hg : (∫ x, G x) = 1) (hO : MeasurableSet O) (hp : 0 < volume O)

def sharpProfiles (N : ℕ) (M : ℝ) (G : Signal d) : Set (Profile O N) :=
  {T | T ∈ full B hc ho N G M ∧
    IsTheta atTop (fun p => infDist T (limited B hc ho N G M p)) (fun p : ℕ => 1/(p:ℝ)^2)}

private theorem close_infinite {X : Type*} [MetricSpace X] {S : Set X} {x : X}
    (h : x ∈ closure S) (hx : x ∉ S) : S.Infinite :=
  fun hf => hx (hf.isClosed.closure_eq ▸ h)

include hc hM ho in
theorem constant_not_sharp (N : ℕ) (G : Signal d) :
    point B hc ho N G (fun _ => M) ∉ sharpProfiles B hc ho N M G := by
  rintro ⟨_,h⟩
  obtain ⟨p,hp,hp'⟩ := (h.symm.isBigO.eq_zero_imp.and (eventually_ge_atTop 1)).exists
  have hm := constant_admissible (d := d) (show ‖M‖ ≤ M by rw [Real.norm_of_nonneg hM.le])
  have he : 1 / (p:ℝ)^2 = 0 :=
    hp (infDist_zero_of_mem ⟨_,⟨hm,constant_cutoff _ _⟩,rfl⟩)
  exact (show 0 < 1 / (p:ℝ)^2 by positivity).ne' he

include hc hM hG ho hN hn hg hO hp

theorem sharp_accumulation :
    point B hc ho N G (fun _ => M) ∈ closure (sharpProfiles B hc ho N M G) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨V,hV,hm,hm',h⟩ :=
    sharp_rate B hc hM hG hn hg hO ho hp (show 0 < ε / (‖G‖+1) by positivity)
  refine ⟨point B hc ho N G V,⟨⟨V,hV,rfl⟩,?_⟩,?_⟩
  · simp_rw [← best_eq B hc ho G hM.le N]
    exact (h N hN).1.1
  rw [dist_eq_rms]
  apply lt_of_le_of_lt (rms_le B G (fun _ => M) V hc ho hN)
  rw [← field_sub (U := fun _ => M) G (integrable_const _) hV.integrable]
  have hu := shift_box hV
  have hl := hu.norm_le_mass
  rw [mass_eq hu.integrable] at hl
  exact (smooth_norm _ G).trans_lt ((mul_le_mul hl (lt_add_one _).le (norm_nonneg _) hm.le).trans_lt
    ((lt_div_iff₀ (by positivity)).mp hm'))

theorem infinitely_many_targets : (sharpProfiles B hc ho N M G).Infinite :=
  close_infinite (sharp_accumulation B hc hM hG ho hN hn hg hO hp)
    (constant_not_sharp B hc hM ho N G)

end BlochApprox.ND
