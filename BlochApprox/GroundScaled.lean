import BlochApprox.GroundComparison
import BlochApprox.ResponsePatch
import BlochApprox.SlackField

/-! The scaled equation for the first continuum eigenvalue. -/

open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section
namespace BlochApprox.Harmonics.Response

local instance instGroundScaledPositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instGroundScaledLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

def loss (B : Momentum ≃L[ℝ] Momentum) (c d : ℝ) {σ M : ℝ} (hσ : 0 < σ)
    (U : BoundedCellSource M) (k : BrillouinZone B) :=
  (c*‖k.val‖^2 + M - Many.band B (c:=c) hσ U (0:Fin 1) k) / d

variable (B : Momentum ≃L[ℝ] Momentum) {c d σ M : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hσ : 0 < σ) (U : BoundedCellSource M) (k : BrillouinZone B) {b : ℝ}

theorem mass_formula : mass U = M - (cellCoeff U.value 0).re := by
  have h := coeff_deficit U 0
  rw [if_pos rfl] at h
  have hm : cellCoeff (fun x => M - U.value x) 0 = (mass U : ℂ) := by
    simp only [cellCoeff,neg_zero,cellCharacter_zero_index,mass,integral_complex_ofReal,one_mul]
  rw [hm] at h
  simpa only [Complex.ofReal_re,Complex.sub_re] using congrArg Complex.re h

include hd in
private theorem row_coeff (i : Grid) :
    (gaussianWeight B (σ^2/2) (i 0,i 1) : ℂ) * cellCoeff U.value (i 0,i 1) =
      (if i = 0 then (M:ℂ) else 0) - (d:ℂ) * field B σ d U i := by
  rw [field_eq, mul_div_cancel₀ _ (by exact_mod_cast hd.ne' : (d:ℂ) ≠ 0)]
  ring

include hc hd in
theorem scaled_rows (hx : Size (field B σ d U) b) :
    ∃ v : Seq, (∃ i, v i ≠ 0) ∧ Bdd v 1 ∧ ∀ j : Grid,
      ((kinetic B c k.val j / d + loss B c d hσ U k : ℝ) : ℂ) * v j =
        row (field B σ d U) v j := by
  obtain ⟨v,hn,hv,he⟩ := Ground.exists_rows B hc hσ U k
  refine ⟨v,hn,hv,fun j => ?_⟩
  let F := fun i : Grid => (if i = 0 then (M:ℂ) else 0) * v (j-i)
  have hF : HasSum F ((M:ℂ) * v j) := by
    have e : F = fun i => if i = 0 then (M:ℂ) * v j else 0 := by
      funext i
      by_cases hi : i = 0 <;> simp [F,hi]
    rw [e]
    exact hasSum_ite_eq _ _
  have hs := (hx.row_sum (show Bdd v 1 from hv) j).of_norm.hasSum
  have ht := (hF.sub (hs.mul_left (d:ℂ))).tsum_eq
  have hrow : (∑' i : Grid, (gaussianWeight B (σ^2/2) (i 0,i 1) : ℂ) *
      cellCoeff U.value (i 0,i 1) * v (j-i)) =
      (M:ℂ) * v j - (d:ℂ) * row (field B σ d U) v j := by
    refine Eq.trans ?_ ht
    apply tsum_congr
    intro i
    rw [row_coeff B hd]
    dsimp only [F,Pi.sub_apply]
    ring
  have h := he j
  rw [hrow] at h
  rw [loss,kinetic, ← add_div,Complex.ofReal_div, div_mul_eq_mul_div, div_eq_iff
    (by exact_mod_cast hd.ne' : (d : ℂ) ≠ 0)]
  push_cast at h ⊢
  linear_combination h

theorem kinetic_nonneg (j : Grid) (hc : 0 < c) : 0 ≤ kinetic B c k.val j := by
  have he : reciprocalVector B (-j) = -reciprocalVector B j := by
    unfold reciprocalVector
    rw [← map_neg B]
    congr 1
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    ext i
    simp
  have h := k.property (-j)
  rw [he, sub_neg_eq_add, add_comm] at h
  exact mul_nonneg hc.le (sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h))

theorem norm_sup {v : Seq} (hn : ∃ i, v i ≠ 0) (hv : Bdd v 1) :
    ∃ t : ℝ, 0 < t ∧ Bdd v t ∧ ∀ s, Bdd v s → t ≤ s := by
  have hb : BddAbove (range fun i => ‖v i‖) := ⟨1,by rintro _ ⟨i,rfl⟩; exact hv i⟩
  let t := sSup (range fun i => ‖v i‖)
  have hh : Bdd v t := fun i => le_csSup hb (mem_range_self i)
  obtain ⟨i,hi⟩ := hn
  exact ⟨t,(norm_pos_iff.mpr hi).trans_le (hh i),hh,fun _ h =>
    csSup_le ⟨_,mem_range_self 0⟩ (by rintro _ ⟨i,rfl⟩; exact h i)⟩

include hc hd in
theorem loss_bounds (hx : Size (field B σ d U) b) :
    mass U / d ≤ loss B c d hσ U k ∧ loss B c d hσ U k ≤ b := by
  have hlo : mass U / d ≤ loss B c d hσ U k := by
    rw [loss,mass_formula]
    exact div_le_div_of_nonneg_right (by linarith [Ground.band_le B hc hσ U k]) hd.le
  have hp : 0 ≤ loss B c d hσ U k := (div_nonneg (mass_nonneg U) hd.le).trans hlo
  obtain ⟨v,hn,hv,he⟩ := scaled_rows B hc hd hσ U k hx
  obtain ⟨t,ht,hb,hs⟩ := norm_sup hn hv
  refine ⟨hlo,?_⟩
  by_cases hl : loss B c d hσ U k = 0
  · rw [hl]
    exact (norm_nonneg _).trans (hx.le 0)
  have hL := lt_of_le_of_ne hp (Ne.symm hl)
  have bound : Bdd v (b*t / loss B c d hσ U k) := by
    intro j
    have hq := hx.row_le hb j
    have hk := div_nonneg (kinetic_nonneg B k j hc) hd.le
    rw [← he j,norm_mul,Complex.norm_real,Real.norm_of_nonneg (add_nonneg hk hp)] at hq
    exact (le_div_iff₀' hL).mpr
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hk) (norm_nonneg _)).trans hq)
  exact le_of_mul_le_mul_right ((le_div_iff₀' hL).mp (hs _ bound)) ht

end BlochApprox.Harmonics.Response

#print axioms BlochApprox.Harmonics.Response.scaled_rows
#print axioms BlochApprox.Harmonics.Response.loss_bounds
