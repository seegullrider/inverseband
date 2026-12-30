import BlochApprox.ResponseAverage
import BlochApprox.TargetEquivalence

/-! Whole-zone RMS controls all positive-measure patch averages. -/

open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology
noncomputable section
namespace BlochApprox.Harmonics.Response

variable (B : Momentum ≃L[ℝ] Momentum)

theorem patch_le_rms (S : Set (BrillouinZone B)) (f : BrillouinZone B → ℝ)
    (hf : Continuous f) :
    |∫ k in S, f k ∂brillouinMeasure B| ≤
      Real.sqrt (∫ k, (f k)^2 ∂brillouinMeasure B) := by
  letI := brillouinMeasure_probability B
  let μ := brillouinMeasure B
  let r := ∫ k, |f k| ∂μ
  have hi : Integrable (fun k => |f k|) μ :=
    hf.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsq : Integrable (fun k => (f k)^2) μ :=
    (hf.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h : |∫ k in S, f k ∂μ| ≤ r := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [Real.norm_eq_abs]
    exact setIntegral_le_integral hi (Eventually.of_forall fun _ => abs_nonneg _)
  have hvar : (∫ k, (2*r) * |f k| ∂μ) ≤ (∫ k, (f k)^2 + r^2 ∂μ) := by
    apply integral_mono (hi.const_mul _) (hsq.add (integrable_const _))
    intro k
    change 2*r*|f k| ≤ (f k)^2 + r^2
    nlinarith [sq_nonneg (|f k|-r), sq_abs (f k)]
  rw [integral_const_mul, integral_add hsq (integrable_const _),
    integral_const, measureReal_univ_eq_one, one_smul] at hvar
  change 2*r*r ≤ (∫ k, (f k)^2 ∂μ) + r^2 at hvar
  have hr : r^2 ≤ ∫ k, (f k)^2 ∂μ := by nlinarith
  exact h.trans ((Real.le_sqrt (integral_nonneg (fun _ => abs_nonneg _))
    (integral_nonneg (fun _ => sq_nonneg _))).mpr hr)

theorem avg_lipschitz {c d σ M : ℝ} (hc : 0 < c) (hd : 0 < d) (hσ : 0 < σ)
    (S : Set (BrillouinZone B)) (hS : 0 < (brillouinMeasure B).real S) :
    ∃ C : ℝ, 0 < C ∧ ∀ V U : BoundedCellSource M,
      |avg B c d hσ S V - avg B c d hσ S U| ≤
        C * firstZoneGaussianRms B c (Many.target B hc hσ 1 V) hσ U := by
  letI := brillouinMeasure_probability B
  refine ⟨1 / d / (brillouinMeasure B).real S, by positivity, ?_⟩
  intro V U
  let f (k : BrillouinZone B) :=
    Many.band B (c:=c) hσ U (0:Fin 1) k - Many.band B (c:=c) hσ V (0:Fin 1) k
  have hf : Continuous f := (Many.band_continuous B hc hσ U (0:Fin 1)).sub
    (Many.band_continuous B hc hσ V (0:Fin 1))
  have hi (T : BoundedCellSource M) : IntegrableOn (loss B c d hσ T) S (brillouinMeasure B) :=
    (continuous_loss B d hc hσ T).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : (fun k => loss B c d hσ V k - loss B c d hσ U k) = fun k => f k / d := by
    funext k
    unfold loss f
    ring
  unfold avg meanOn
  rw [← sub_div, ← integral_sub (hi V) (hi U), he, integral_div, abs_div, abs_div,
    abs_of_pos hd, abs_of_pos hS, Many.rms_eq, Fin.sum_univ_one, Nat.cast_one, Real.sqrt_one, div_one]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (patch_le_rms B S f hf) hd.le) hS.le).trans_eq ?_
  unfold f
  ring

end BlochApprox.Harmonics.Response

#print axioms BlochApprox.Harmonics.Response.patch_le_rms
#print axioms BlochApprox.Harmonics.Response.avg_lipschitz
