import BlochApprox.ResponseGain
import BlochApprox.SlackPerturb
import BlochApprox.BraggBalls
import BlochApprox.CosineTest
import BlochApprox.ScoreMaximum

open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section
namespace BlochApprox.Harmonics.Response

local instance instGeneralObstructionPositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instGeneralObstructionLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- A maximizer of the two-observation score is a single realizable witness.
The estimate holds against each bounded cutoff candidate individually. -/
theorem obstruction (B : Momentum ≃L[ℝ] Momentum) {c M σ ε : ℝ}
    (hc : 0 < c) (hM : 0 < M) (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ (V : BoundedCellSource M) (a : ℝ), 0 < mass V ∧ mass V < ε ∧ 0 < a ∧
      ∀ (p : ℕ) (U : BoundedCellSource M), U ∈ boundedCutoff p →
        a / ((p:ℝ)+1)^2 ≤ firstZoneGaussianRms B c (Many.target B hc hσ 1 V) hσ U := by
  obtain ⟨n,hn,hballs⟩ := bragg_balls B hc
  obtain ⟨a,ha,_,htest⟩ := cosine_test B σ hM n hn
  obtain ⟨G,hG,hsize⟩ := size_perturb B hσ hM
  obtain ⟨t,hq⟩ := choose_scale hG ha
  let b := 4*G*t
  let z := a*t/4
  have q : Scale G t b z := hq
  have ht := q.time
  have hz := q.pos
  have hg := q.gp
  obtain ⟨d,hd,hd',A,S,ma,ms,pa,ps,hA,hS⟩ :=
    hballs b (min (M/t) (ε/(4*t))) q.bp q.small (by positivity)
  let P : Window B c d n b := ⟨A,S,ma,ms,pa,ps,hA,hS⟩
  obtain ⟨hx,hy⟩ := hsize d hd
  obtain ⟨l,hl,hop⟩ := hy n hn z hz
  let F := objective B c d G t hσ A S (M:=M)
  obtain ⟨C,hC,hLip⟩ := objective_lipschitz B hc hd hg ht hσ hM A S pa ps
  obtain ⟨V,hmax⟩ := maximum_of_rms_lipschitz B hc hM hσ F hC hLip
  have high : 4*t*z^2 ≤ F V := by
    obtain ⟨T,hm,hf⟩ := htest d t hd ht ((le_div_iff₀ ht).mp (hd'.trans (min_le_left _ _)))
    have hb : G * (mass T/d) ≤ b := by
      rw [hm,q.link]
      nlinarith [mul_pos hg ht]
    obtain ⟨h₁,h₂,_⟩ := P.estimate hc hd hσ T ((hx T).mono hb)
    rw [hm] at h₁ h₂
    exact (q.witness h₁ h₂ (by dsimp [z]; linarith : 4*z ≤ ‖field B σ d T n‖)).trans (hmax T)
  have hsmall : 2*t*z^2 ≤ F V := by linarith [show 0 ≤ t*z^2 by positivity]
  obtain ⟨hm,hf,_⟩ := P.gain hc hd hσ q hx V hsmall
  have hm0 : 0 < mass V := by
    have h := hz.trans_le (hf.trans ((hx V).le n))
    by_contra! hneg
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hg.le
      (div_nonpos_of_nonpos_of_nonneg hneg hd.le))) h
  have hmε : mass V < ε := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*t)).mp (hd'.trans (min_le_right _ _))
    linarith [(div_le_iff₀ hd).mp hm,mul_pos hd ht]
  let R := min (2*t*z^2) (t*z^2*l^2/4)
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨V,R/C,hm0,hmε,by positivity,?_⟩
  intro p U hu
  have hp : 0 < (p:ℝ)+1 := by positivity
  have gap : R/((p:ℝ)+1)^2 ≤ F V - F U := by
    by_cases h : 2*t*z^2 ≤ F U
    · obtain ⟨_,hu',hgain⟩ := P.gain hc hd hσ q hx U h
      obtain ⟨X,Y,H,he₁,he₂,hzero,hH,hmn⟩ := hop p U hu hu'
      have hi := hgain X Y H (l/((p:ℝ)+1)) he₁ he₂ hzero (by positivity) hH hmn
      have hfit : F U + t*z^2*(l/((p:ℝ)+1))^2/4 ≤ F V :=
        hi.elim (fun h' => h'.trans (hmax X)) (fun h' => h'.trans (hmax Y))
      calc
        _ ≤ (t*z^2*l^2/4)/((p:ℝ)+1)^2 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
        _ = t*z^2*(l/((p:ℝ)+1))^2/4 := by
          rw [div_pow l ((p:ℝ)+1),← mul_div_assoc,div_right_comm (t*z^2*l^2) 4]
        _ ≤ _ := by linarith
    · have h₁ : 1 ≤ ((p:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) p]
      exact (div_le_self hR.le h₁).trans ((min_le_left _ _).trans (by linarith))
  rw [div_right_comm]
  exact (div_le_iff₀' hC).mpr (gap.trans ((le_abs_self _).trans (hLip V U)))

end BlochApprox.Harmonics.Response

#print axioms BlochApprox.Harmonics.Response.obstruction
