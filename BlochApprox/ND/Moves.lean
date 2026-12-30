import BlochApprox.ND.Inputs

/-! Two-sided moves by finite differences of clipped inputs. The candidates
need only satisfy a slope bound. No weak chain rule is needed. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

noncomputable section
namespace BlochApprox.ND

variable {d : ℕ} {H M : ℝ}

variable {f g : Cell d → ℝ}

def clip (H η x : ℝ) := min (max x η) (H-η)

theorem clip_near {η x : ℝ} (hη : 0 < η) (hη' : 2*η ≤ H) (hx : x ∈ Icc 0 H) :
    clip H η x ∈ Icc 0 H ∧ ‖clip H η x - x‖ ≤ η := by
  simp only [clip,mem_Icc,Real.norm_eq_abs,abs_le]
  obtain ⟨h,h'⟩ := hx
  rcases le_total x η with h₁|h₁
  · rw [max_eq_right h₁,min_eq_left (by linarith)]
    constructor <;> constructor <;> linarith
  rw [max_eq_left h₁]
  rcases le_total x (H-η) with h₂|h₂
  · rw [min_eq_left h₂]
    constructor <;> constructor <;> linarith
  rw [min_eq_right h₂]
  constructor <;> constructor <;> linarith

theorem clip_feasible {η x y : ℝ} (hx : x ∈ Icc 0 H)
    (hy : ‖y-x‖ ≤ η/2) :
    x + (clip H η y - clip H η x) ∈ Icc 0 H ∧ x - (clip H η y - clip H η x) ∈ Icc 0 H := by
  rw [Real.norm_eq_abs] at hy
  obtain ⟨h,h'⟩ := hx
  have hη := (abs_nonneg _).trans hy
  obtain ⟨h₁,h₂⟩ := abs_le.mp hy
  rcases le_or_gt x (η/2) with hlo|hlo
  · simp only [clip,max_eq_right (show y ≤ η by linarith),max_eq_right (show x ≤ η by linarith),
      sub_self,add_zero,sub_zero,mem_Icc]
    exact ⟨⟨h,h'⟩,h,h'⟩
  rcases le_or_gt (H-η/2) x with hhi|hhi
  · have hi {r : ℝ} (hr : H-η ≤ r) : clip H η r = H-η :=
      min_eq_right (hr.trans (le_max_left _ _))
    rw [hi (r := y) (by linarith),hi (r := x) (by linarith),sub_self,add_zero,sub_zero]
    exact ⟨⟨h,h'⟩,h,h'⟩
  have hle : |clip H η y - clip H η x| ≤ η/2 :=
    (abs_min_sub_min_le_max _ _ _ _).trans (max_le
      ((abs_max_sub_max_le_abs _ _ _).trans hy) (by simpa using hη))
  obtain ⟨ha,hb⟩ := abs_le.mp hle
  constructor <;> constructor <;> linarith

theorem smooth_add (V W : Functional d) (G : Signal d) :
    smooth (V+W) G = smooth V G + smooth W G := by ext; rfl

theorem smooth_sub (V W : Functional d) (G : Signal d) :
    smooth (V-W) G = smooth V G - smooth W G := by ext; rfl

theorem smooth_bound (hf : Admissible H f) (G : Signal d) :
    ‖smooth (charge f) G‖ ≤ H * ‖G‖ :=
  (smooth_norm _ G).trans
    (mul_le_mul_of_nonneg_right (mem_sourceBall.mp hf.charge_mem) (norm_nonneg _))

theorem translate_input (hf : Admissible H f) (a : Cell d) :
    Admissible H (fun x => f (x+a)) :=
  ⟨hf.1.comp (measurable_id.add measurable_const),fun x => hf.2 (x+a)⟩

theorem smooth_translate (hf : Admissible H f) (G : Signal d) (a : Cell d) :
    smooth (charge (fun x => f (x+a))) G = smooth (charge f) (shift a G) := by
  ext x
  rw [smooth_apply,smooth_apply,charge_apply (translate_input hf a).integrable,
    charge_apply hf.integrable]
  rw [← integral_add_right_eq_self (fun y => f y * test (shift a G) x y) a]
  apply integral_congr_ae
  filter_upwards with y
  change f (y+a) * G (x-y) = f (y+a) * G (x-(y+a)+a)
  rw [← sub_sub, sub_add_cancel]

def Realized (H : ℝ) (V : Functional d) (L : ℝ) :=
  ∃ f : Cell d → ℝ, Box H f ∧ Slope f L ∧ charge f = V

theorem smooth_move (hH : 0 < H) {G : Signal d} {G' : Fin d → Signal d} (hG : Smooth1 G G')
    (i : Fin d) (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, ∀ V ∈ inputs d H, ∀ L : ℝ, 0 ≤ L →
      Realized H V L → ∀ s : ℝ, 0 < s → s * (1 + L) ≤ r →
      ∃ w, dist w (smooth V (G' i)) < ε ∧
        smooth V G + s • w ∈ (fun W => smooth W G) '' inputs d H ∧
        smooth V G - s • w ∈ (fun W => smooth W G) '' inputs d H := by
  let η := min (H/2) (ε/(2*(1+‖G' i‖)))
  have hη : 0 < η := by unfold η; positivity
  have hη' : 2*η ≤ H := by linarith [show η ≤ H/2 from min_le_left _ _]
  have hη'' : η * ‖G' i‖ ≤ ε/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*(1+‖G' i‖))).mp
      (show η ≤ ε/(2*(1+‖G' i‖)) from min_le_right _ _)
    linarith
  obtain ⟨δ,hδ,hd⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hG i).tendsto_slope_zero
    (ε/(2*H)) (by positivity)
  refine ⟨min (η/2) (δ/2),by positivity,?_⟩
  rintro _ _ L hL ⟨f,hf,hl,rfl⟩ s hs hs'
  have hsd : s < δ := by nlinarith [(le_min_iff.mp hs').2]
  have hsl : L*s ≤ η/2 := by nlinarith [(le_min_iff.mp hs').1]
  let a := axis i (s : UnitAddCircle)
  let g := fun x => clip H η (f x)
  have hg : Box H g :=
    ⟨(hf.1.max measurable_const).min measurable_const,
      fun x => (clip_near hη hη' (hf.2 x)).1⟩
  have hgf : Admissible η (fun x => g x - f x) :=
    ⟨hg.1.sub hf.1,fun x => (clip_near hη hη' (hf.2 x)).2⟩
  let B := s⁻¹ • (shift a G - G)
  have hB : ‖B - G' i‖ < ε/(2*H) := by
    have h := hd (x := s) hs.ne' (by simpa [Real.dist_eq,abs_of_pos hs] using hsd)
    simpa [a,B,dist_eq_norm] using h
  let w := smooth (charge g) B
  refine ⟨w,?_,?_⟩
  · have h1 : ‖smooth (charge g) (B - G' i)‖ < ε/2 := by
      apply (smooth_bound hg.admissible _).trans_lt
      have h := (lt_div_iff₀ (by positivity : 0 < 2*H)).mp hB
      linarith
    have h2 := (smooth_bound hgf (G' i)).trans hη''
    rw [charge_sub hg.integrable hf.integrable,smooth_sub] at h2
    rw [map_sub] at h1
    rw [dist_eq_norm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (smooth (charge g) (G' i)) _).trans_lt
      (by unfold w; linarith only [h1,h2])
  let u := fun x => g (x+a) - g x
  have hu := translate_input hg.admissible a
  have hi : Integrable u := hu.integrable.sub hg.integrable
  have he : smooth (charge u) G = s • w := by
    unfold u w B
    rw [charge_sub hu.integrable hg.integrable,smooth_sub,smooth_translate hg.admissible,
      map_smul,smul_inv_smul₀ hs.ne',map_sub]
  have hm : Measurable u := hu.1.sub hg.1
  have ok (x : Cell d) : f x + u x ∈ Icc 0 H ∧ f x - u x ∈ Icc 0 H := by
    apply clip_feasible (hf.2 x)
    have h := hl x i s
    rw [abs_of_pos hs] at h
    exact h.trans hsl
  rw [← he]
  constructor
  · refine ⟨_, ⟨fun x => f x + u x,⟨hf.1.add hm,fun x => (ok x).1⟩,rfl⟩,?_⟩
    simp only [charge_add hf.integrable hi,smooth_add]
  · refine ⟨_, ⟨fun x => f x - u x,⟨hf.1.sub hm,fun x => (ok x).2⟩,rfl⟩,?_⟩
    simp only [charge_sub hf.integrable hi,smooth_sub]

end BlochApprox.ND
