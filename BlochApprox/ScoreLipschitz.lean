import BlochApprox.ResponseScore
import BlochApprox.ResponseMean

/-! Uniform score control by the actual first-band RMS. -/

open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology
noncomputable section

namespace BlochApprox.Harmonics.Response

def objective (B : Momentum ≃L[ℝ] Momentum) (c d G t : ℝ) {σ M : ℝ} (hσ : 0 < σ)
    (A S : Set (BrillouinZone B)) (U : BoundedCellSource M) :=
  score G t (avg B c d hσ A U) (avg B c d hσ S U)

theorem avg_bound (B : Momentum ≃L[ℝ] Momentum) {c d σ M : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hσ : 0 < σ) (hM : 0 < M)
    (A : Set (BrillouinZone B)) (hA : 0 < (brillouinMeasure B).real A) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ U : BoundedCellSource M, |avg B c d hσ A U| ≤ L := by
  letI := brillouinMeasure_probability B
  let K := ∑' i, weight B σ i
  have hk : 0 ≤ K := tsum_nonneg (fun _ => (Real.exp_pos _).le)
  let L := K * (2*M/d)
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨L,hl,fun U => ?_⟩
  have hm : mass U ≤ 2*M := by
    rw [mass_formula]
    have hh := (Complex.abs_re_le_norm (cellCoeff U.value 0)).trans
      (cellCoeff_norm_le U.value U.cap 0)
    linarith [(abs_le.mp hh).1]
  have hp (k : BrillouinZone B) : ‖loss B c d hσ U k‖ ≤ L := by
    have h := loss_bounds B hc hd hσ U k (size_field B hσ hd U)
    rw [Real.norm_of_nonneg ((div_nonneg (mass_nonneg U) hd.le).trans h.1)]
    exact h.2.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm hd.le) hk)
  unfold avg meanOn
  rw [abs_div, abs_of_pos hA, ← Real.norm_eq_abs, div_le_iff₀ hA]
  have h := norm_integral_le_of_norm_le_const (C := L)
    (μ := (brillouinMeasure B).restrict A) (Eventually.of_forall hp)
  simpa only [Measure.real, Measure.restrict_apply_univ, mul_comm L] using h

private theorem score_diff {G t A S a s L C D r : ℝ}
    (hg : 0 < G) (ht : 0 < t) (hA : |A| ≤ L) (ha : |a| ≤ L)
    (h₁ : |A-a| ≤ C*r) (h₂ : |S-s| ≤ D*r) :
    |score G t A S - score G t a s| ≤ (t*(D+C) + 4*G*(C*(2*L+2*t)))*r := by
  have eq : score G t A S - score G t a s =
      t*((S-s)-(A-a)) - 4*G*((A-a)*(A+a-2*t)) := by unfold score; ring
  have hm : |A+a-2*t| ≤ 2*L+2*t := by
    apply abs_le.mpr
    obtain ⟨hA₁,hA₂⟩ := abs_le.mp hA
    obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
    constructor <;> linarith
  rw [eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos ht, abs_mul (4*G), abs_of_pos (by positivity : 0 < 4*G),
    abs_mul (A-a)]
  have h₃ := mul_le_mul h₁ hm (abs_nonneg _) ((abs_nonneg _).trans h₁)
  have h₄ := (abs_sub (S-s) (A-a)).trans (add_le_add h₂ h₁)
  exact (add_le_add (mul_le_mul_of_nonneg_left h₄ ht.le)
    (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 4*G))).trans_eq (by ring)

theorem objective_lipschitz (B : Momentum ≃L[ℝ] Momentum) {c d G t σ M : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hg : 0 < G) (ht : 0 < t) (hσ : 0 < σ) (hM : 0 < M)
    (A S : Set (BrillouinZone B)) (hA : 0 < (brillouinMeasure B).real A)
    (hS : 0 < (brillouinMeasure B).real S) :
    ∃ C : ℝ, 0 < C ∧ ∀ V U : BoundedCellSource M,
      |objective B c d G t hσ A S V - objective B c d G t hσ A S U| ≤
        C * firstZoneGaussianRms B c (Many.target B hc hσ 1 V) hσ U := by
  obtain ⟨L,hL,hb⟩ := avg_bound B hc hd hσ hM A hA
  obtain ⟨C,hC,h₁⟩ := avg_lipschitz B (M:=M) hc hd hσ A hA
  obtain ⟨D,hD,h₂⟩ := avg_lipschitz B (M:=M) hc hd hσ S hS
  exact ⟨t*(D+C) + 4*G*(C*(2*L+2*t)), by positivity,
    fun V U => score_diff hg ht (hb V) (hb U) (h₁ V U) (h₂ V U)⟩

theorem objective_bound (B : Momentum ≃L[ℝ] Momentum) {c d G t σ M : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hg : 0 < G) (ht : 0 < t) (hσ : 0 < σ) (hM : 0 < M)
    (A S : Set (BrillouinZone B)) (hA : 0 < (brillouinMeasure B).real A)
    (hS : 0 < (brillouinMeasure B).real S) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ U : BoundedCellSource M, |objective B c d G t hσ A S U| ≤ L := by
  obtain ⟨C,hC,h₁⟩ := avg_bound B hc hd hσ hM A hA
  obtain ⟨D,hD,h₂⟩ := avg_bound B hc hd hσ hM S hS
  refine ⟨t*(D+C)+4*G*(C+t)^2,by positivity,fun U => ?_⟩
  unfold objective score
  refine (abs_sub _ _).trans ?_
  rw [abs_mul t, abs_of_pos ht, abs_mul (4*G), abs_of_pos (by positivity : 0 < 4*G),
    abs_pow]
  exact add_le_add (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (h₂ U) (h₁ U))) ht.le) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      (add_le_add (h₁ U) (abs_of_pos ht).le)) 2) (by positivity))

end BlochApprox.Harmonics.Response

#print axioms BlochApprox.Harmonics.Response.objective_lipschitz
#print axioms BlochApprox.Harmonics.Response.objective_bound
