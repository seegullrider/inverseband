import BlochApprox.ND.QuarticDistance

/-! Smooth competitors approximating each arc, including its endpoints. -/
open MeasureTheory Set Filter Real UnitAddTorus
open scoped Topology ENNReal ComplexConjugate

noncomputable section
namespace BlochApprox.ND.Quartic

local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

def soft (m : ℝ) (n : ℕ) (x : X) :=
  (1 + exp ((n:ℝ)*(-1+(n:ℝ)*(cos (π*m)-C₁ x))))⁻¹

theorem soft_box (m : ℝ) (n : ℕ) : Box 1 (soft m n) := by
  refine ⟨(show Continuous (soft m n) by
    unfold soft
    apply Continuous.inv₀
    · have := C₁.continuous
      fun_prop
    · intro; positivity).measurable,
    fun x => ?_⟩
  unfold soft
  exact ⟨by positivity,inv_le_one_of_one_le₀ (by simp [exp_nonneg])⟩

theorem soft_smooth (m : ℝ) (n : ℕ) : ContDiff ℝ ⊤ (fun t : ℝ => soft m n (pt t)) := by
  simp only [soft,c_pt]
  exact (contDiff_const.add (contDiff_const.mul
    (contDiff_const.add (contDiff_const.mul (contDiff_const.sub
      (contDiff_const.mul contDiff_id).cos)))).exp).inv (fun x => by positivity)

theorem soft_tendsto (m : ℝ) (x : X) :
    Tendsto (fun n => soft m n x) atTop (𝓝 (arc m x)) := by
  let c := cos (π*m) - C₁ x
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  unfold arc
  split
  next h =>
    have hc : c ≤ 0 := sub_nonpos.mpr h
    have ht : Tendsto (fun n : ℕ => (n:ℝ)*(-1+(n:ℝ)*c)) atTop atBot := by
      refine tendsto_atBot_mono ?_ (tendsto_neg_atTop_atBot.comp hn)
      intro n
      change (n:ℝ)*(-1+(n:ℝ)*c) ≤ -(n:ℝ)
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (n:ℝ)) hc]
    have hv := ((tendsto_exp_atBot.comp ht).const_add 1).inv₀ (by norm_num : (1:ℝ)+0 ≠ 0)
    simpa only [Function.comp_def,add_zero,inv_one] using hv
  next h =>
    have hc : 0 < c := sub_pos.mpr (lt_of_not_ge h)
    have ht := hn.atTop_mul_atTop₀ (tendsto_atTop_add_const_left atTop (-1) (hn.atTop_mul_const hc))
    exact (tendsto_atTop_add_const_left atTop 1 (tendsto_exp_atTop.comp ht)).inv_tendsto_atTop

theorem soft_dist (m : ℝ) (g : X → ℝ) (hg : Box 1 g) :
    Tendsto (fun n => separation (soft m n) g) atTop (𝓝 (separation (arc m) g)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => ((soft_box m n).1.sub hg.1).norm.aestronglyMeasurable) (integrable_const _)
  · intro n
    filter_upwards with x
    simp only [Real.norm_eq_abs,abs_abs,abs_le]
    have a := (soft_box m n).2 x
    have b := hg.2 x
    constructor <;> linarith [a.1,a.2,b.1,b.2]
  · exact ae_of_all _ (fun x => ((soft_tendsto m x).sub_const (g x)).abs)


theorem soft_field (α m : ℝ) :
    Tendsto (fun n => field (kernel α) (soft m n)) atTop (𝓝 (field (kernel α) (arc m))) := by
  have h := (soft_dist m _ (arc_box m)).mul_const ‖kernel α‖
  have e : separation (arc m) (arc m) = 0 := by simp [separation]
  rw [e,zero_mul] at h
  exact tendsto_iff_dist_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds h (fun n => dist_nonneg) (fun n => field_lip α (soft_box m n) (arc_box m)))

theorem soft_mass {m : ℝ} (hm : m ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => ∫ x, soft m n x) atTop (𝓝 m) := by
  have h := avg.continuous.continuousAt.tendsto.comp (soft_field 1 m)
  simp only [Function.comp_def,field_profile (soft_box m _),field_profile (arc_box m),
    avg_profile,arc_mass hm] at h
  exact h

end BlochApprox.ND.Quartic
