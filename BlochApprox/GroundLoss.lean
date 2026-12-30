import BlochApprox.GroundScaled
import BlochApprox.ResponseCore

/-! Normalization of the actual first eigenvector in a patch with positive kinetic gaps. -/

open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section
namespace BlochApprox.Harmonics.Response

local instance instGroundLossPositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instGroundLossLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable (B : Momentum ≃L[ℝ] Momentum) {c d σ M : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hσ : 0 < σ) (U : BoundedCellSource M) (k : BrillouinZone B) {b : ℝ}

private theorem kinetic_zero : kinetic B c k.val 0 = 0 := by
  have hz : reciprocalVector B 0 = 0 := by
    unfold reciprocalVector
    rw [map_eq_zero_iff B B.injective]
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    ext i
    simp
  simp [kinetic,hz]

private theorem row_normalized {x v : Seq} {L : ℝ} (hx : Size x b)
    (h0 : v 0 ≠ 0) (hv : ∀ i ≠ 0, ‖v i‖ ≤ b * ‖v 0‖)
    (hL : ‖(L:ℂ)‖ ≤ b)
    (u : Seq) (hu : ∀ i, u i = if i = 0 then (L:ℂ) else v i / v 0) :
    Bdd u b ∧ ∀ j, row x v j / v 0 = x j + row x (tail u) j := by
  have hb : Bdd u b := by
    intro i
    rw [hu i]
    split
    · exact hL
    · rename_i hi
      rw [norm_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr h0)).mpr (hv i hi)
  refine ⟨hb,fun j => ?_⟩
  have he : (fun i => v i / v 0) = spike 0 1 + tail u := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp [h0,spike]
    · simp [hi,spike,tail,hu]
  have hrow : row x v j / v 0 = row x (fun i => v i / v 0) j := by
    unfold row
    rw [← tsum_div_const]
    apply tsum_congr
    intro i
    ring
  rw [hrow,he,row_add_right hx (Bdd.spike_le 0 (le_refl ‖(1:ℂ)‖)) hb.tail_le]
  have ht : row x (spike 0 1) j = x j := by
    unfold row
    rw [tsum_eq_single j]
    · simp [spike]
    · intro i hi
      simp [spike, show j-i ≠ 0 from sub_ne_zero.mpr (Ne.symm hi)]
  rw [ht]

include hc hd in
theorem loss_sol (hx : Size (field B σ d U) b) {n : Grid}
    (g : Gap (invGap B c d k.val) n b)
    (hkin : ∀ j ≠ 0, d ≤ kinetic B c k.val j) :
    ∃ u, Sol (invGap B c d k.val) b (field B σ d U) u ∧
      u 0 = (loss B c d hσ U k : ℂ) := by
  let L := loss B c d hσ U k
  have hl := loss_bounds B hc hd hσ U k hx
  have hp : 0 ≤ L := (div_nonneg (mass_nonneg U) hd.le).trans hl.1
  have hL : ‖(L:ℂ)‖ ≤ b := by
    rw [Complex.norm_real,Real.norm_of_nonneg hp]
    exact hl.2
  obtain ⟨v,hn,hv,he⟩ := scaled_rows B hc hd hσ U k hx
  obtain ⟨t,ht,hb,hs⟩ := norm_sup hn hv
  have hcap (j : Grid) (hj : j ≠ 0) : ‖v j‖ ≤ b * t := by
    have hq := hx.row_le hb j
    have hz : 1 ≤ kinetic B c k.val j / d + L :=
      (one_le_div hd).mpr (hkin j hj) |>.trans (le_add_of_nonneg_right hp)
    rw [← he j,norm_mul,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans hz)] at hq
    exact (le_mul_of_one_le_left (norm_nonneg _) hz).trans hq
  have heq : t = ‖v 0‖ := by
    refine le_antisymm ?_ (hb 0)
    have hB : t ≤ max ‖v 0‖ (b*t) := by
      apply hs
      intro j
      by_cases hj : j = 0
      · rw [hj]
        exact le_max_left _ _
      · exact (hcap _ hj).trans (le_max_right _ _)
    rcases le_max_iff.mp hB with h | h
    · exact h
    · exfalso
      exact (not_lt.mpr h) (mul_lt_of_lt_one_left ht (by linarith [g.small]))
  have h0 : v 0 ≠ 0 := norm_pos_iff.mp (heq ▸ ht)
  let u : Seq := fun i => if i = 0 then (L:ℂ) else v i / v 0
  have hu : u 0 = (L:ℂ) := if_pos rfl
  rw [heq] at hcap
  obtain ⟨huB,huR⟩ := row_normalized hx h0 hcap hL u (fun _ => rfl)
  refine ⟨u,⟨hx,huB.mono (by linarith [g.pos]), fun i => ?_⟩,hu⟩
  rw [← huR i,← he i,hu]
  by_cases hi : i = 0
  · subst i
    rw [hu, g.zero, kinetic_zero, zero_div, zero_add,tail_zero, mul_zero,sub_zero,
      Complex.ofReal_one, one_mul, mul_div_cancel_right₀ _ h0]
  · have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have hk : (kinetic B c k.val i : ℂ) ≠ 0 := by
      exact_mod_cast (hd.trans_le (hkin i hi)).ne'
    rw [invGap,if_neg hi,tail,if_neg hi,show u i = v i / v 0 from if_neg hi]
    dsimp only [L]
    push_cast
    field_simp
    ring

end BlochApprox.Harmonics.Response

#print axioms BlochApprox.Harmonics.Response.loss_sol
