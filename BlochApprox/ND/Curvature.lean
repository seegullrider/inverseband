import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-! A second-variation test for approximation with a limited slope. -/

open Set Filter
open scoped Topology

noncomputable section

namespace BlochApprox.ND

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Second derivative along a straight line. -/
def bend (J : E → ℝ) (x z : E) := fderiv ℝ (fderiv ℝ J) x z z

theorem bend_continuous {J : E → ℝ} {x : E} (h : ContDiffAt ℝ 2 J x) (z : E) :
    ContinuousAt (fun p : E × E => bend J p.1 p.2) (x,z) := by
  have hh : ContinuousAt (fderiv ℝ (fderiv ℝ J)) x :=
    ((h.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) (by simp)).continuousAt
  have ev : Continuous (fun p : (E →L[ℝ] E →L[ℝ] ℝ) × E => p.1 p.2 p.2) :=
    (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
  exact ev.continuousAt.comp ((hh.comp (f := Prod.fst) (continuousAt_fst (p := (x,z)))).prodMk_nhds
    continuousAt_snd)

theorem line_first {J : E → ℝ} {x z : E} {s : ℝ}
    (h : DifferentiableAt ℝ J (x + s • z)) :
    HasDerivAt (fun t : ℝ => J (x + t • z)) (fderiv ℝ J (x + s • z) z) s := by
  have hl : HasDerivAt (fun t : ℝ => x + t • z) z s := by
    simpa using ((hasDerivAt_id' s).smul_const z).const_add x
  exact h.hasFDerivAt.comp_hasDerivAt s hl

theorem line_second {J : E → ℝ} {x z : E} {s : ℝ}
    (h : ContDiffAt ℝ 2 J (x + s • z)) :
    HasDerivAt (fun t : ℝ => fderiv ℝ J (x + t • z) z) (bend J (x + s • z) z) s := by
  have hl : HasDerivAt (fun t : ℝ => x + t • z) z s := by
    simpa using ((hasDerivAt_id' s).smul_const z).const_add x
  have h' : DifferentiableAt ℝ (fderiv ℝ J) (x + s • z) := (h.fderiv_right (m := 1) le_rfl).differentiableAt le_rfl
  have h₂ : HasDerivAt (fun t : ℝ => fderiv ℝ J (x + t • z))
      (fderiv ℝ (fderiv ℝ J) (x + s • z) z) s := h'.hasFDerivAt.comp_hasDerivAt s hl
  have h₃ := h₂.clm_apply (hasDerivAt_const s z)
  rw [map_zero, add_zero] at h₃
  exact h₃

theorem central_difference {J : E → ℝ} {x z : E} {s b : ℝ} (hs : 0 ≤ s)
    (h : ∀ t ∈ Icc (-s) s, ContDiffAt ℝ 2 J (x + t • z) ∧ b ≤ bend J (x + t • z) z) :
    b * s^2 ≤ J (x + s • z) + J (x - s • z) - 2 * J x := by
  let g (t : ℝ) := J (x + t • z) - b / 2 * (t * t)
  let g' (t : ℝ) := fderiv ℝ J (x + t • z) z - b / 2 * (t + t)
  have hd (t : ℝ) (ht : t ∈ Icc (-s) s) : HasDerivAt g (g' t) t := by
    have hl := line_first ((h t ht).1.differentiableAt (by norm_num))
    simpa only [one_mul,mul_one] using
      hl.sub (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul (b/2))
  have hd' (t : ℝ) (ht : t ∈ interior (Icc (-s) s)) :
      HasDerivAt (deriv g) (bend J (x + t • z) z - b) t := by
    have eq : deriv g =ᶠ[𝓝 t] g' := by
      filter_upwards [mem_interior_iff_mem_nhds.mp ht] with u hu
      exact (hd u hu).deriv
    refine HasDerivAt.congr_of_eventuallyEq (f := g') ?_ eq
    have hl := line_second (h t (interior_subset ht)).1
    have h₂ := hl.sub (((hasDerivAt_id' t).add (hasDerivAt_id' t)).const_mul (b/2))
    rwa [show b / 2 * (1+1) = b by ring] at h₂
  have cv : ConvexOn ℝ (Icc (-s) s) g :=
    convexOn_of_deriv2_nonneg (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd' t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        change 0 ≤ deriv (deriv g) t
        rw [(hd' t ht).deriv]
        exact sub_nonneg.mpr (h t (interior_subset ht)).2)
  have hs' := neg_le_self hs
  have a := cv.2 (show -s ∈ Icc (-s) s from ⟨le_rfl,hs'⟩)
    (show s ∈ Icc (-s) s from ⟨hs',le_rfl⟩) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul, show (1:ℝ)/2 * -s + 1/2 * s = 0 by ring] at a
  simp only [g, zero_smul, add_zero, neg_smul, ← sub_eq_add_neg] at a
  linarith only [a]


theorem uniform_bend {J : E → ℝ} {x z : E} (h : ContDiffAt ℝ 2 J x)
    (hp : 0 < bend J x z) :
    ∃ b > 0, ∃ δ > 0, ∀ y w : E, dist y x < δ → dist w z < δ →
    ∀ t : ℝ, |t| < δ →
      ContDiffAt ℝ 2 J (y + t • w) ∧ b ≤ bend J (y + t • w) w := by
  let T : E × E × ℝ → E × E := fun p => (p.1 + p.2.2 • p.2.1, p.2.1)
  have hc : Continuous T := by unfold T; fun_prop
  have lim : Tendsto T (𝓝 (x,z,0)) (𝓝 (x,z)) := by
    simpa [T] using (hc.tendsto (x,z,0))
  have near := h.eventually (by norm_num)
  have near' := (bend_continuous h z).eventually
    (lt_mem_nhds (show bend J x z / 2 < bend J x z by linarith))
  obtain ⟨δ,hd,H⟩ := Metric.eventually_nhds_iff.mp
    ((((continuous_fst.tendsto (x,z)).comp lim).eventually near).and (lim.eventually near'))
  refine ⟨bend J x z / 2, by positivity, δ, hd, fun y w hy hw t ht => ?_⟩
  have e : dist (y,w,t) (x,z,(0:ℝ)) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hy, by simpa [Prod.dist_eq,Real.norm_eq_abs] using And.intro hw ht⟩
  exact ⟨(H e).1, (H e).2.le⟩


/-- Compactness converts local two-sided improvements into a uniform slope law.
`realized x L` says that x admits a representative of slope at most L. -/
theorem slope_gap {X I : Type*} [TopologicalSpace X] {S : Set X} (hS : IsCompact S)
    (F : X → E) (Z : I → X → E) (J : E → ℝ) (realized : X → ℝ → Prop)
    (hF : ContinuousOn F S) (hZ : ∀ i, ContinuousOn (Z i) S)
    (hJ : ContinuousOn (fun x => J (F x)) S)
    (move : ∀ (i : I) (ε : ℝ), 0 < ε → ∃ d > 0, ∀ x ∈ S, ∀ L : ℝ, 0 ≤ L →
      realized x L → ∀ s : ℝ, 0 < s → s * (1 + L) ≤ d →
      ∃ w, dist w (Z i x) < ε ∧ F x + s • w ∈ F '' S ∧ F x - s • w ∈ F '' S)
    {m : ℝ} (hmax : ∀ x ∈ S, J (F x) ≤ m)
    (curved : ∀ x ∈ S, J (F x) = m →
      ContDiffAt ℝ 2 J (F x) ∧ ∃ i, 0 < bend J (F x) (Z i x)) :
    ∃ a > 0, ∀ x ∈ S, ∀ L : ℝ, 0 ≤ L → realized x L →
      a ≤ (m - J (F x)) * (1 + L)^2 := by
  let P (T : Set X) := ∃ a > 0, ∀ x ∈ T, ∀ L : ℝ, 0 ≤ L → realized x L →
      a ≤ (m - J (F x)) * (1 + L)^2
  change P S
  refine hS.induction_on ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro A B h ⟨a,ha,hb⟩
    exact ⟨a,ha,fun x hx => hb x (h hx)⟩
  · rintro A B ⟨a,ha,h⟩ ⟨b,hb,g⟩
    refine ⟨min a b,lt_min ha hb,fun x hx L hL hr => ?_⟩
    rcases hx with hx|hx
    · exact (min_le_left _ _).trans (h x hx L hL hr)
    · exact (min_le_right _ _).trans (g x hx L hL hr)
  intro x hx
  rcases (hmax x hx).lt_or_eq with hlt|he
  · let a := (m - J (F x))/2
    have ha : 0 < a := by unfold a; linarith
    have hevt : ∀ᶠ y in 𝓝[S] x, J (F y) < m - a :=
      (hJ x hx).eventually (gt_mem_nhds (by unfold a; linarith))
    refine ⟨_,hevt, a, ha, fun y hy L hL _ => ?_⟩
    change J (F y) < m - a at hy
    exact le_trans (show a ≤ m - J (F y) by linarith)
      (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith)))
  obtain ⟨hsm,i,hi⟩ := curved x hx he
  obtain ⟨b,hb,δ,hd,hh⟩ := uniform_bend hsm hi
  obtain ⟨d,h₁,hm⟩ := move i (δ/2) (by positivity)
  let r := min d (δ/2)
  have hr : 0 < r := lt_min h₁ (by positivity)
  have near : ∀ᶠ y in 𝓝[S] x, y ∈ S ∧ dist (F y) (F x) < δ ∧ dist (Z i y) (Z i x) < δ/2 :=
    eventually_mem_nhdsWithin.and
      (((hF x hx).eventually (Metric.ball_mem_nhds _ hd)).and
       ((hZ i x hx).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < δ/2))))
  refine ⟨_,near,b*r^2/2,by positivity,fun y hy L hL hreal => ?_⟩
  obtain ⟨hy,hyF,hyZ⟩ := hy
  let s := r/(1+L)
  have hL' : 0 < 1 + L := by linarith
  have hs : 0 < s := div_pos hr hL'
  have hs' : s * (1+L) = r := div_mul_cancel₀ _ hL'.ne'
  obtain ⟨w,hw,⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩ :=
    hm y hy L hL hreal s hs (hs'.le.trans (min_le_left _ _))
  have hw' := (dist_triangle w (Z i y) (Z i x)).trans_lt (by linarith : _ < δ)
  have hsd : s < δ := lt_of_le_of_lt (le_mul_of_one_le_right hs.le
    (show 1 ≤ 1+L by linarith)) (hs'.trans_lt ((min_le_right d (δ/2)).trans_lt (by linarith)))
  have gg := central_difference (J := J) (x := F y) (z := w) (b := b) hs.le
    (fun t ht => hh _ _ hyF hw' t ((abs_le.mpr ht).trans_lt hsd))
  rw [← eu,← ev] at gg
  have lo : b*s^2/2 ≤ m - J (F y) := by linarith only [gg,hmax u hu,hmax v hv]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right lo (sq_nonneg _))
  rw [← hs']
  exact le_of_eq (by ring)

end BlochApprox.ND
