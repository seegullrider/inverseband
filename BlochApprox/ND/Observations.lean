import BlochApprox.ND.Trial

/-! An abstract two-observation obstruction. Neither observation must identify
the source. Compact sets of fields and normalized fields are sufficient. -/

open Set Filter
open scoped Topology

noncomputable section
namespace BlochApprox.ND

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {X I : Type*} [TopologicalSpace X] {S : Set X}

/-- Transfer a gap of the penalized objective to a distance in observation space. -/
theorem observation_gap (hS : IsCompact S) (F : X → E) (Z : I → X → E)
    (A D : E → ℝ) (realized : X → ℝ → Prop)
    (hF : ContinuousOn F S) (hZ : ∀ i, ContinuousOn (Z i) S)
    (hA : ContinuousOn A (F '' S)) (hD : ContinuousOn D (F '' S))
    (move : ∀ (i : I) (ε : ℝ), 0 < ε → ∃ d > 0, ∀ x ∈ S, ∀ L : ℝ, 0 ≤ L →
      realized x L → ∀ s : ℝ, 0 < s → s * (1 + L) ≤ d →
      ∃ w, dist w (Z i x) < ε ∧ F x + s • w ∈ F '' S ∧ F x - s • w ∈ F '' S)
    (t K : ℝ) {u : X} (hu : u ∈ S)
    (hmax : IsMaxOn (fun x => score A D K (t,F x)) S u)
    (curved : ∀ x ∈ S, score A D K (t,F x) = score A D K (t,F u) →
      ContDiffAt ℝ 2 (score A D K) (t,F x) ∧ ∃ i, 0 < bend (score A D K) (t,F x) (0,Z i x)) :
    ∃ a > 0, ∀ x ∈ S, ∀ L : ℝ, 0 ≤ L → realized x L →
      a ≤ (|A (F x) - A (F u)| + |D (F x) - D (F u)|) * (1 + L)^2 := by
  have hJ : ContinuousOn (fun x => score A D K (t,F x)) S := by
    exact (hD.comp hF (mapsTo_image F S)).sub (continuousOn_const.mul
      (((hA.comp hF (mapsTo_image F S)).sub continuousOn_const).pow 2))
  have h := slope_gap hS (fun x => (t,F x)) (fun i x => ((0:ℝ),Z i x)) (score A D K)
    realized (continuousOn_const.prodMk hF) (fun i => continuousOn_const.prodMk (hZ i)) hJ
    (by
      intro i ε hε
      obtain ⟨d,hd,hh⟩ := move i ε hε
      refine ⟨d,hd,fun x hx L hL hr s hs hs' => ?_⟩
      obtain ⟨w,hw,⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := hh x hx L hL hr s hs hs'
      exact ⟨(0,w),by simpa [Prod.dist_eq,hε] using hw,⟨a,ha,by simp [ea,Prod.smul_mk]⟩,
        ⟨b,hb,by simp [eb,Prod.smul_mk]⟩⟩)
    (m := score A D K (t,F u)) (fun _ hx => hmax hx) curved
  obtain ⟨a,ha,gap⟩ := h
  obtain ⟨B,hB,lip⟩ := score_lipschitz (hS.image_of_continuousOn hF) hA D t K
  refine ⟨a/B,by positivity, fun x hx L hL hr => (div_le_iff₀ hB).2 ?_⟩
  rw [mul_comm _ B,← mul_assoc]
  exact (gap _ hx _ hL hr).trans (mul_le_mul_of_nonneg_right
    (lip _ (mem_image_of_mem _ hu) _ (mem_image_of_mem _ hx)) (sq_nonneg _))

/-- The same small target works for every slope budget. -/
theorem two_observations (hS : IsCompact S) (F : X → E) (Z : I → X → E) (m : X → ℝ)
    (A D : E → ℝ) (realized : X → ℝ → Prop)
    (hF : ContinuousOn F S) (hZ : ∀ i, ContinuousOn (Z i) S)
    (hA : ContinuousOn A (F '' S)) (hD : ContinuousOn D (F '' S))
    (ha : ContDiffAt ℝ 2 A 0) (hd : ContDiffAt ℝ 2 D 0)
    (ha₀ : A 0 = 0) (hd₀ : D 0 = 0) (hd₁ : fderiv ℝ D 0 = 0)
    {R : ℝ} (hR : 0 < R)
    (bounds : ∀ x ∈ S, 0 ≤ m x ∧ m x ≤ A (F x) ∧ ‖F x‖ ≤ R * m x)
    (sample : ∃ x ∈ S, 0 < bend D 0 (F x) ∧ ∀ s ∈ Ioc (0:ℝ) 1, s • F x ∈ F '' S)
    {T : Set (E × (I → E))} (hT : IsCompact T)
    (normal : ∀ x ∈ S, 0 < m x → ∃ y ∈ T, F x = m x • y.1 ∧ ∀ i, Z i x = m x • y.2 i)
    (dir : ∀ y ∈ T, 0 < bend D 0 y.1 →
      ∃ i, 0 < bend D 0 (y.2 i) ∧ fderiv ℝ A 0 (y.2 i) = 0)
    (move : ∀ (i : I) (ε : ℝ), 0 < ε → ∃ d > 0, ∀ x ∈ S, ∀ L : ℝ, 0 ≤ L →
      realized x L → ∀ s : ℝ, 0 < s → s * (1 + L) ≤ d →
      ∃ w, dist w (Z i x) < ε ∧ F x + s • w ∈ F '' S ∧ F x - s • w ∈ F '' S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ S, 0 < m u ∧ m u < ε ∧ ∃ a > 0, ∀ x ∈ S, ∀ L : ℝ, 0 ≤ L → realized x L →
      a ≤ (|A (F x) - A (F u)| + |D (F x) - D (F u)|) * (1 + L)^2 := by
  obtain ⟨C,hC,quad⟩ := quadratic_bound (hS.image_of_continuousOn hF) hD hd hd₀ hd₁
  let B := C*R^2
  have hB : 0 < B := by unfold B; positivity
  have le (x : X) (hx : x ∈ S) : D (F x) ≤ B * A (F x)^2 := by
    obtain ⟨_,hm,hn⟩ := bounds x hx
    have hle := hn.trans (mul_le_mul_of_nonneg_left hm hR.le)
    refine (quad _ (mem_image_of_mem _ hx)).trans ?_
    unfold B
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) hC.le
  have mpos (x : X) (hx : x ∈ S) (hp : 0 < D (F x)) : 0 < m x := by
    obtain ⟨hm,_,hn⟩ := bounds x hx
    refine hm.lt_of_ne ?_
    intro he
    rw [← he,mul_zero] at hn
    rw [norm_le_zero_iff.mp hn,hd₀] at hp
    exact (lt_irrefl _ hp)
  obtain ⟨w,hw,hw',hs⟩ := sample
  obtain ⟨b,hb,trial⟩ := positive_trial ha hd ha₀ hd₀ hd₁ hw'
  let K := 4*B
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨δ,hδ,hcur⟩ := uniform_score (K := K) hT ha hd ha₀ hd₀ hd₁ dir hb
  obtain ⟨s,hs',hl,htest⟩ := trial (min δ (ε/2)) (lt_min hδ (by positivity))
  obtain ⟨v,hv,he⟩ := hs s hs'
  let t := A (s • F w)
  have ht : 0 < t := by
    have hn : F w ≠ 0 := by intro h; simp [h,bend] at hw'
    have ne : F v ≠ 0 := he ▸ smul_ne_zero hs'.1.ne' hn
    obtain ⟨_,hm,h⟩ := bounds v hv
    have hp := lt_of_lt_of_le (norm_pos_iff.mpr ne) h
    have hmv := pos_of_mul_pos_right hp hR.le
    unfold t
    rw [← he]
    exact hmv.trans_le hm
  have hc : ContinuousOn (fun x => score A D K (t,F x)) S :=
    (hD.comp hF (mapsTo_image F S)).sub (continuousOn_const.mul
      (((hA.comp hF (mapsTo_image F S)).sub continuousOn_const).pow 2))
  obtain ⟨u,hu,hu'⟩ := hS.exists_isMaxOn ⟨w,hw⟩ hc
  have high : b*t^2 ≤ score A D K (t,F u) := by
    refine le_trans ?_ (hu' hv)
    simpa [score,he,t] using htest
  have top (x : X) (hx : x ∈ S) (e : score A D K (t,F x) = score A D K (t,F u)) :
      0 < m x ∧ m x < 2*t ∧ b*t^2 ≤ D (F x) := by
    rw [← e] at high
    have hp := lt_of_lt_of_le (by positivity : 0 < b*t^2) high
    have hle : score A D K (t,F x) ≤ D (F x) :=
      sub_le_self _ (mul_nonneg hK.le (sq_nonneg _))
    exact ⟨mpos x hx (hp.trans_le hle), (bounds x hx).2.1.trans_lt
      (score_localize hB ht (le x hx) hp), high.trans hle⟩
  obtain ⟨hmu,hmu',_⟩ := top u hu rfl
  have ht' : t < min δ (ε/2) := hl
  refine ⟨u,hu,hmu,by linarith [(lt_min_iff.mp ht').2],
    observation_gap hS F Z A D realized hF hZ hA hD move t K hu hu' ?_⟩
  intro x hx e
  obtain ⟨hm,hm',hg⟩ := top x hx e
  obtain ⟨y,hy,hf,hz⟩ := normal x hx hm
  rw [hf] at hg ⊢
  obtain ⟨hsm,i,hi⟩ := hcur _ hy t _ ht (lt_min_iff.mp ht').1 hm hm'.le hg
  exact ⟨hsm,i,by rw [hz]; exact hi⟩

end BlochApprox.ND
