import BlochApprox.ND.Score

/-! Testing the penalty along a positive ray and bounding it on compact sets. -/

open Set Filter
open scoped Topology

noncomputable section
namespace BlochApprox.ND

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {A D : E → ℝ}

theorem positive_trial (hA : ContDiffAt ℝ 2 A 0) (hD : ContDiffAt ℝ 2 D 0)
    (ha : A 0 = 0) (hd : D 0 = 0) (hd' : fderiv ℝ D 0 = 0)
    {w : E} (hw : 0 < bend D 0 w) :
    ∃ b > 0, ∀ δ > 0, ∃ s ∈ Ioc (0:ℝ) 1, A (s • w) < δ ∧ b*(A (s • w))^2 ≤ D (s • w) := by
  have lim : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_id.smul continuous_const : Continuous
      (fun t : ℝ => t • w)).tendsto 0)
  have df : HasDerivAt (fun t : ℝ => A (t • w)) (fderiv ℝ A 0 w) 0 := by
    simpa using along_first (J := A) (s := 0) (z := w)
      (by simpa using hA.differentiableAt (by norm_num))
  let B := |fderiv ℝ A 0 w| + 1
  have hB : 0 < B := by unfold B; positivity
  have slope : ∀ᶠ s in 𝓝[>] (0:ℝ), |s⁻¹ * A (s • w)| < B := by
    have h := (df.tendsto_slope_zero.norm.mono_left (nhdsGT_le_nhdsNE 0)).eventually
      (gt_mem_nhds (lt_add_one _))
    simpa [smul_eq_mul,ha,Real.norm_eq_abs,B,abs_mul,abs_inv] using h
  have near := (lim.eventually (hD.eventually (by norm_num))).and
    ((lim.prodMk_nhds (tendsto_const_nhds (x := w))).eventually
      ((bend_continuous hD w).eventually (lt_mem_nhds (show bend D 0 w / 2 < bend D 0 w by linarith))))
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp near
  refine ⟨bend D 0 w / (4*B^2), by positivity, fun δ hδ => ?_⟩
  have small : ∀ᶠ s in 𝓝[>] (0:ℝ), A (s • w) < δ := ((hA.continuousAt.tendsto.comp lim).eventually
    (gt_mem_nhds (show A 0 < δ by rwa [ha]))).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,⟨hs,hs'⟩,hsr,hsB,hsδ⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT (one_pos : (0:ℝ) < 1))).and
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hr)).and (slope.and small))).exists
  have rr (t : ℝ) (ht : t ∈ Icc (0:ℝ) s) : dist t 0 < r := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt hsr.2
  obtain ⟨u,hu,he⟩ := quadratic_ray hd hd' hs (w := w) (fun t ht => (hh (rr t ht)).1)
  have hu' : bend D 0 w / 2 < bend D (u • w) w := (hh (rr u (Ioo_subset_Icc_self hu))).2
  rw [abs_mul,abs_inv,abs_of_pos hs,inv_mul_lt_iff₀ hs] at hsB
  refine ⟨s,⟨hs,hs'⟩,hsδ,?_⟩
  have hb := pow_le_pow_left₀ (abs_nonneg _) hsB.le 2
  rw [sq_abs] at hb
  apply le_trans (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ bend D 0 w / (4*B^2)))
  rw [show bend D 0 w / (4 * B^2) * (s*B)^2 = s^2 * (bend D 0 w / 2)/2 by
        field_simp; ring]
  linarith only [he,mul_le_mul_of_nonneg_left hu'.le (sq_nonneg s)]

theorem score_localize {a d C t : ℝ} (hC : 0 < C) (ht : 0 < t)
    (h : d ≤ C * a^2) (hpos : 0 < d - (4*C) * (a-t)^2) : a < 2*t := by
  by_contra! hg
  have hs := pow_le_pow_left₀ (show 0 ≤ a by linarith)
    (show a ≤ 2*(a-t) by linarith) 2
  linarith only [h,hpos,mul_le_mul_of_nonneg_left hs hC.le]

omit [NormedSpace ℝ E] in
theorem score_lipschitz {S : Set E} (hS : IsCompact S) (hA : ContinuousOn A S) (D : E → ℝ)
    (t K : ℝ) :
    ∃ B > 0, ∀ v ∈ S, ∀ w ∈ S, score A D K (t,v) - score A D K (t,w) ≤
      B * (|A w - A v| + |D w - D v|) := by
  obtain ⟨c,hc⟩ := hS.exists_bound_of_continuousOn (hA.sub (continuousOn_const (c := t)))
  let B := 1 + |K| * (|c|+|c|)
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨B,zero_lt_one.trans_le hB,fun v hv w hw => ?_⟩
  have ha : |K * (A w - t + (A v - t))| ≤ B := by
    rw [abs_mul]
    have hv' := (hc _ hv).trans (le_abs_self _)
    have hw' := (hc _ hw).trans (le_abs_self _)
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hw' hv'))
      (abs_nonneg K)).trans (le_add_of_nonneg_left one_pos.le)
  calc
    _ = K * (A w - t + (A v - t)) * (A w - A v) + (D v - D w) := by
      simp only [score]; ring
    _ ≤ _ := by
      rw [mul_add B]
      apply add_le_add
      · refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      · rw [abs_sub_comm]
        exact (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) hB)


end BlochApprox.ND
