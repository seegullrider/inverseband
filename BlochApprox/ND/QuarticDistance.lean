import BlochApprox.ND.QuarticScore

/-! Distances to the entire optimal set, allowing every phase. -/
open MeasureTheory Set Filter Real UnitAddTorus
open scoped Topology ENNReal ComplexConjugate

noncomputable section
namespace BlochApprox.ND.Quartic

local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

variable {α m : ℝ} {f g : X → ℝ}

def optimal (α : ℝ) := {f : X → ℝ | Box 1 f ∧ score α (field (kernel α) f) = 0}
def half := arc (1/2)
def loss (α : ℝ) (f : X → ℝ) := -score α (field (kernel α) f)
def separation (f g : X → ℝ) := ∫ x, |f x - g x|
def sourceDist (α : ℝ) (f : X → ℝ) := sInf (separation f '' optimal α)
def fieldDist (α : ℝ) (f : X → ℝ) :=
  Metric.infDist (field (kernel α) f) (field (kernel α) '' optimal α)

theorem half_optimal (ha : α ≠ 0) : half ∈ optimal α := by
  refine ⟨arc_box _,?_⟩
  rw [half,score_arc ha (by norm_num : (1/2:ℝ) ∈ Icc 0 1)]
  norm_num

theorem mass_distance (hf : Box 1 f) (hg : Box 1 g) :
    |(∫ x, f x) - ∫ x, g x| ≤ separation f g := by
  rw [← integral_sub hf.integrable hg.integrable]
  simpa [Real.norm_eq_abs,separation] using
    norm_integral_le_integral_norm (fun x => f x - g x)

theorem source_bounds (ha : α ≠ 0) (hf : Box 1 f) :
    |(∫ x, f x) - 1/2| ≤ sourceDist α f ∧ sourceDist α f ≤ separation f half := by
  have hl (g) (hg : g ∈ optimal α) := mass_distance hf hg.1
  have h₁ : ∀ y ∈ separation f '' optimal α, |(∫ x, f x) - 1/2| ≤ y := by
    rintro _ ⟨g,hg,rfl⟩
    simpa only [max_mass ha hg.1 hg.2] using hl g hg
  have hm := mem_image_of_mem (separation f) (half_optimal ha)
  exact ⟨le_csInf ⟨_,hm⟩ h₁,csInf_le ⟨_,h₁⟩ hm⟩

theorem field_lower (ha : α ≠ 0) (hf : Box 1 f) :
    |(∫ x, f x) - 1/2| ≤ fieldDist α f := by
  apply (Metric.le_infDist ((show (optimal α).Nonempty from ⟨_,half_optimal ha⟩).image _)).mpr
  rintro _ ⟨g,hg,rfl⟩
  rw [dist_eq_norm]
  let v := field (kernel α) f - field (kernel α) g
  have hl := avg_bound v
  have e : avg v = (∫ x, f x) - 1/2 := by
    unfold v
    rw [map_sub,field_profile hf,field_profile hg.1,avg_profile,avg_profile,
      max_mass ha hg.1 hg.2]
  rw [e] at hl
  exact hl

theorem field_lip (α : ℝ) (hf : Box 1 f) (hg : Box 1 g) :
    dist (field (kernel α) f) (field (kernel α) g) ≤ separation f g * ‖kernel α‖ := by
  rw [dist_eq_norm,← field_sub (kernel α) hf.integrable hg.integrable]
  exact (smooth_norm _ _).trans (mul_le_mul_of_nonneg_right
    (charge_norm (hf.integrable.sub hg.integrable)) (norm_nonneg _))

theorem arc_diff (hm : m ∈ Icc (0:ℝ) 1) (hl : 1/2 ≤ m) :
    separation (arc m) half = m-1/2 := by
  have he (x : X) : |arc m x - half x| = arc m x - half x := by
    apply abs_of_nonneg
    have hc := cos_le_cos_of_nonneg_of_le_pi
      (show 0 ≤ π*(1/2) by positivity)
      (mul_le_of_le_one_right pi_pos.le hm.2) (mul_le_mul_of_nonneg_left hl pi_pos.le)
    unfold half arc
    split_ifs <;> linarith
  unfold separation
  simp_rw [he]
  rw [half,integral_sub (arc_box m).integrable (arc_box _).integrable,
    arc_mass hm,arc_mass (by norm_num : (1/2:ℝ) ∈ Icc 0 1)]

theorem quartic_family (ha : α ≠ 0) {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/2) :
    let f := arc (1/2+δ)
    Box 1 f ∧ loss α f = δ^4 ∧ separation f half = δ ∧ sourceDist α f = δ ∧
      δ ≤ fieldDist α f ∧ fieldDist α f ≤ δ * ‖kernel α‖ := by
  have hm : 1/2+δ ∈ Icc (0:ℝ) 1 := ⟨by positivity,by linarith⟩
  have he : separation (arc (1/2+δ)) half = δ := by rw [arc_diff hm (by linarith)]; ring
  have hb := source_bounds ha (arc_box (1/2+δ))
  have h := field_lower ha (arc_box (1/2+δ))
  rw [arc_mass hm,add_sub_cancel_left,abs_of_pos hd,he] at hb
  rw [arc_mass hm,add_sub_cancel_left,abs_of_pos hd] at h
  refine ⟨arc_box _,?_,he,le_antisymm hb.2 hb.1,h,?_⟩
  · rw [loss,score_arc ha hm,add_sub_cancel_left,neg_neg]
  apply (Metric.infDist_le_dist_of_mem (mem_image_of_mem _ (half_optimal ha))).trans
  exact (field_lip α (arc_box _) (arc_box _)).trans_eq (congrArg (· * ‖kernel α‖) he)
end BlochApprox.ND.Quartic
