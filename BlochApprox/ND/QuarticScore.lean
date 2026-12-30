import BlochApprox.ND.QuarticField

/-! A smooth objective with positive translation-tangent Hessian and
quartic decay in a different direction. -/
open MeasureTheory Set Filter Real UnitAddTorus
open scoped Topology ENNReal ComplexConjugate

noncomputable section
namespace BlochApprox.ND.Quartic

local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

variable {α m : ℝ} {f : X → ℝ}

def score (α : ℝ) (v : Y) : ℝ :=
  cosinePart α v ^ 2 + sinePart α v ^ 2 - envelope (avg v) ^ 2 - (avg v - 1/2)^4

theorem score_smooth (α : ℝ) : ContDiff ℝ 2 (score α) := by
  unfold score envelope
  have h : ContDiff ℝ 2 avg := avg.contDiff
  exact ((((cosinePart α).contDiff.pow 2).add ((sinePart α).contDiff.pow 2)).sub
    (((contDiff_const.mul h).sin.div_const π).pow 2)).sub ((h.sub contDiff_const).pow 4)

theorem score_field (ha : α ≠ 0) (hf : Box 1 f) :
    score α (field (kernel α) f) =
    first f ^ 2 + second f ^ 2 - envelope (∫ x, f x) ^ 2 - ((∫ x, f x) - 1/2)^4 := by
  rw [field_profile hf,score,read_cos ha,read_sin ha,avg_profile]

theorem score_arc (ha : α ≠ 0) (hm : m ∈ Icc (0:ℝ) 1) :
    score α (field (kernel α) (arc m)) = -((m-1/2)^4) := by
  rw [score_field ha (arc_box m),arc_exact hm,arc_mass hm]
  ring

theorem score_le (ha : α ≠ 0) (hf : Box 1 f) : score α (field (kernel α) f) ≤ 0 := by
  rw [score_field ha hf]
  exact sub_nonpos.mpr ((sub_nonpos.mpr (moment_bound hf)).trans (by positivity))

theorem max_mass (ha : α ≠ 0) (hf : Box 1 f) (h : score α (field (kernel α) f) = 0) :
    (∫ x, f x) = 1/2 := by
  rw [score_field ha hf] at h
  by_contra hn
  have hp := pow_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)) 2
  linarith only [h,moment_bound hf,show 0 < ((∫ x, f x)-1/2)^4 by convert hp using 1; ring]

theorem bend_profile (ha : α ≠ 0) (m a b : ℝ) :
    bend (score α) (profile α m a b) (tangent α a b) = 8 * π^2 * (a^2+b^2) := by
  let v := profile α m a b
  let z := tangent α a b
  let B := 8 * π^2 * (a^2+b^2)
  have he (t : ℝ) : score α (v + t • z) = score α v + B/2*t^2 := by
    simp only [score,map_add,map_smul,smul_eq_mul,v,z,tangent,avg_profile,
      read_cos ha,read_sin ha,B, mul_zero,add_zero]
    ring
  have hd (s : ℝ) : fderiv ℝ (score α) (v + s • z) z = B*s := by
    have h := line_first (J := score α) (x := v) (z := z) (s := s)
      ((score_smooth α).differentiable (by norm_num) _)
    simp_rw [he] at h
    exact h.unique (by
      convert (((hasDerivAt_id' s).pow 2).const_mul (B/2)).const_add (score α v) using 1
      norm_num
      ring)
  have h := line_second (J := score α) (x := v) (z := z) (s := 0) (score_smooth α).contDiffAt
  simp_rw [hd,zero_smul,add_zero] at h
  exact h.unique (by simpa using (hasDerivAt_id' (0:ℝ)).const_mul B)


theorem bend_eight {D : Fin 1 → Y} (hD : Smooth1 (kernel α) D) (ha : α ≠ 0)
    (hf : Box 1 f) (h : score α (field (kernel α) f) = 0) :
    bend (score α) (field (kernel α) f) (field (D 0) f) = 8 := by
  have hm := max_mass ha hf h
  rw [score_field ha hf,hm,sub_self,zero_pow (by decide : 4 ≠ 0),sub_zero] at h
  have e : first f ^ 2 + second f ^ 2 = (1/π)^2 := by
    rw [sub_eq_zero.mp h,envelope,show π*(1/2)=π/2 by ring,sin_pi_div_two]
  have hz : field (D 0) f = tangent α (first f) (second f) := by
    have hp : Partial (field (kernel α) f) 0 (field (D 0) f) :=
      smooth1_iff.mp (smooth_deriv (charge f) hD) 0
    rw [field_profile hf] at hp
    ext x
    simpa using (hp x 0).unique ((profile_partial α (∫ x, f x) (first f) (second f)) x 0)
  rw [hz,field_profile hf,bend_profile ha,e]
  field_simp

theorem score_gap (ha : α ≠ 0) :
    ∃ a > 0, ∀ f, Box 1 f → ∀ L : ℝ, 0 ≤ L → Slope f L →
      a ≤ (0 - score α (field (kernel α) f)) * (1+L)^2 := by
  obtain ⟨D,hD⟩ := (cosine_smooth (d := 1) (fun _ => 1) α).first
  refine translation_gap zero_lt_one hD (score α) (score_smooth α).continuous.continuousOn
    (fun _ hf => score_le ha hf) (fun _ hf h => ⟨(score_smooth α).contDiffAt, 0, ?_⟩)
  exact lt_of_lt_of_eq (by norm_num : (0:ℝ) < 8) (bend_eight hD ha hf h).symm


theorem invariant (α : ℝ) (v : Y) (x : X) :
    score α (shift x v) = score α v := by
  have hm : avg (shift x v) = avg v := obs_shift 1 v x
  have h₁ : shift x C₁ = C₁ x • C₁ - S₁ x • S₁ := by
    ext y
    simp [shift_apply,c_add,mul_comm]
  have h₂ : shift x S₁ = S₁ x • C₁ + C₁ x • S₁ := by
    ext y
    simp [shift_apply,s_add,mul_comm]
  have h := obs_shift v C₁ x
  have k := obs_shift v S₁ x
  rw [h₁,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
  rw [h₂,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at k
  unfold score
  rw [hm]
  simp only [sinePart,cosinePart,ContinuousLinearMap.smul_apply,smul_eq_mul,
    obs_symm C₁,obs_symm S₁,← h,← k]
  linear_combination -(2/α)^2 * (obs (shift x v) C₁ ^ 2 + obs (shift x v) S₁ ^ 2) * unit x

end BlochApprox.ND.Quartic
