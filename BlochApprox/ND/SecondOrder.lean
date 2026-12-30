import BlochApprox.ND.Curvature

/-! Second-order expansions along rays and localization of maxima. -/

open Set Filter
open scoped Topology

noncomputable section
namespace BlochApprox.ND

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem along_first {J : E → ℝ} {z : E} {s : ℝ}
    (h : DifferentiableAt ℝ J (s • z)) :
    HasDerivAt (fun t : ℝ => J (t • z)) (fderiv ℝ J (s • z) z) s := by
  simpa only [zero_add] using line_first (x := 0) (z := z) (s := s)
    (J := J) (by simpa using h)

theorem along_second {J : E → ℝ} {z : E} {s : ℝ}
    (h : ContDiffAt ℝ 2 J (s • z)) :
    HasDerivAt (fun t : ℝ => fderiv ℝ J (t • z) z) (bend J (s • z) z) s := by
  simpa only [zero_add] using line_second (x := 0) (z := z) (s := s)
    (J := J) (by simpa using h)

/-- Cauchy's mean value theorem twice. -/
theorem quadratic_ray {D : E → ℝ} (h₀ : D 0 = 0) (h₁ : fderiv ℝ D 0 = 0)
    {s : ℝ} (hs : 0 < s) {w : E} (h : ∀ t ∈ Icc (0:ℝ) s, ContDiffAt ℝ 2 D (t • w)) :
    ∃ t ∈ Ioo (0:ℝ) s, 2 * D (s • w) = s^2 * bend D (t • w) w := by
  let f := fun t : ℝ => D (t • w)
  let g := fun t : ℝ => fderiv ℝ D (t • w) w
  let q := fun t : ℝ => t*t
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) s) : HasDerivAt f (g t) t :=
    along_first ((h t ht).differentiableAt (by norm_num))
  have hq (t : ℝ) : HasDerivAt q (2*t) t := by
    simpa only [one_mul, mul_one, two_mul] using ((hasDerivAt_id' t).mul (hasDerivAt_id' t))
  obtain ⟨u,hu,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f g hs
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => hd t (Ioo_subset_Icc_self ht))
    q (fun t => 2*t) (fun t _ => (hq t).continuousAt.continuousWithinAt) (fun t _ => hq t)
  have hg (t : ℝ) (ht : t ∈ Icc (0:ℝ) u) : HasDerivAt g (bend D (t • w) w) t :=
    along_second (h t ⟨ht.1,ht.2.trans hu.2.le⟩)
  obtain ⟨t,ht,hg'⟩ := exists_hasDerivAt_eq_slope g (fun t => bend D (t • w) w) hu.1
    (fun t h' => (hg t h').continuousAt.continuousWithinAt) (fun t h' => hg t (Ioo_subset_Icc_self h'))
  refine ⟨t,⟨ht.1,ht.2.trans hu.2⟩,?_⟩
  have hg0 : g 0 = 0 := by simp [g,h₁]
  rw [hg0,sub_zero,sub_zero,eq_div_iff hu.1.ne'] at hg'
  change (s*s-0*0)*g u = (D (s • w) - D ((0:ℝ) • w)) * (2*u) at he
  rw [zero_smul,h₀,← hg'] at he
  apply mul_right_cancel₀ hu.1.ne'
  linear_combination -he

theorem quadratic_bound {S : Set E} (hS : IsCompact S)
    {D : E → ℝ} (hD : ContinuousOn D S) (hd : ContDiffAt ℝ 2 D 0)
    (h₀ : D 0 = 0) (h₁ : fderiv ℝ D 0 = 0) :
    ∃ C > 0, ∀ x ∈ S, D x ≤ C * ‖x‖^2 := by
  let T := fderiv ℝ (fderiv ℝ D)
  have ht : ContinuousAt T 0 :=
    ((hd.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) (by simp)).continuousAt
  have hn : Tendsto (fun x => ‖T x‖) (𝓝 0) (𝓝 ‖T 0‖) := by
    have H : Continuous (fun w : E →L[ℝ] E →L[ℝ] ℝ => ‖w‖) := continuous_norm (E := E →L[ℝ] E →L[ℝ] ℝ)
    exact (H.tendsto (T 0)).comp ht
  have near0 : ∀ᶠ x in 𝓝 (0 : E), ‖T x‖ < ‖T 0‖ + 1 :=
    hn.eventually (gt_mem_nhds (lt_add_one ‖T 0‖))
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp
    ((hd.eventually (by norm_num)).and near0)
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn hD
  refine ⟨max (‖T 0‖+1) (|B| / r^2), lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun x hx => ?_⟩
  rcases lt_or_ge ‖x‖ r with hlt|hge
  · have near (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        ContDiffAt ℝ 2 D (t • x) ∧ ‖T (t • x)‖ < ‖T 0‖+1 := by
      apply h
      rw [dist_zero_right,norm_smul,Real.norm_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hlt
    obtain ⟨t,ht',he⟩ := quadratic_ray h₀ h₁ one_pos (w := x) (fun t ht => (near t ht).1)
    rw [one_smul,one_pow,one_mul] at he
    have hq : bend D (t • x) x ≤ (‖T 0‖+1)*‖x‖^2 := by
      rw [sq,← mul_assoc]
      exact (le_abs_self _).trans (((T (t • x)).le_opNorm₂ x x).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (near t (Ioo_subset_Icc_self ht')).2.le (norm_nonneg _)) (norm_nonneg _)))
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    linarith only [he,hq,show 0 ≤ (‖T 0‖+1)*‖x‖^2 by positivity]
  · have e := (le_abs_self (D x)).trans ((hB x hx).trans (le_abs_self _))
    refine e.trans ?_
    have sqle := pow_le_pow_left₀ hr.le hge 2
    calc
      |B| = (|B| / r^2) * r^2 := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ _ := mul_le_mul (le_max_right _ _) sqle (sq_nonneg _) (le_trans (by positivity)
        (le_max_left _ _))


end BlochApprox.ND
