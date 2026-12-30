import BlochApprox.ND.MassMoves

/-! A closed set of allowed masses covers both unrestricted and prescribed mass. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators

noncomputable section
namespace BlochApprox.ND
variable {d : ℕ} {H : ℝ}
local instance : Fact (1 ≤ (1:ℝ≥0∞)) := ⟨le_rfl⟩

variable {G : Kernel d} {D : Fin d → Kernel d}

theorem translation_gap_closed (hH : 0 < H) (hG : W11 G D) {P : Set ℝ} (hP : IsClosed P)
    (J : Signal d → ℝ) (hJ : ContinuousOn J (rawField G '' sliceBox d H P)) {m : ℝ}
    (hmax : ∀ f ∈ sliceBox d H P, J (rawField G f) ≤ m)
    (curved : ∀ f ∈ sliceBox d H P, J (rawField G f) = m →
      ContDiffAt ℝ 2 J (rawField G f) ∧
      ∃ i, 0 < bend J (rawField G f) (rawField (D i) f)) :
    ∃ a > 0, ∀ f ∈ sliceBox d H P, ∀ L : ℝ, 0 ≤ L → Slope f L →
      a ≤ (m - J (rawField G f)) * (1+L)^2 := by
  have sub : source '' sliceBox d H P ⊆ sourceBall (Kernel d) H := by
    rw [source_slice hH.le]
    exact inter_subset_left
  have hc := (rough_cont hH.le G).mono sub
  have ht : MapsTo (fun V => rough V G) (source '' sliceBox d H P)
      (rawField G '' sliceBox d H P) := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨f,hf,rfl⟩
  obtain ⟨a,ha,h⟩ := slope_gap (compact_slice hH.le hP) (fun V => rough V G)
    (fun i V => rough V (D i)) J (inSlice P H) hc
    (fun i => (rough_cont hH.le (D i)).mono sub)
    (hJ.comp hc ht) (slice_move hH hG P)
    (m := m) (by rintro _ ⟨f,hf,rfl⟩; exact hmax f hf)
    (by rintro _ ⟨f,hf,rfl⟩; exact curved f hf)
  exact ⟨a,ha,fun f hf L hL hs => h _ ⟨f,hf,rfl⟩ L hL ⟨f,hf,hs,rfl⟩⟩

theorem translation_gap_w11 (hH : 0 < H) (hG : W11 G D)
    (J : Signal d → ℝ) (hJ : ContinuousOn J (rawField G '' {f | Box H f})) {m : ℝ}
    (hmax : ∀ f, Box H f → J (rawField G f) ≤ m)
    (curved : ∀ f, Box H f → J (rawField G f) = m →
      ContDiffAt ℝ 2 J (rawField G f) ∧
      ∃ i, 0 < bend J (rawField G f) (rawField (D i) f)) :
    ∃ a > 0, ∀ f, Box H f → ∀ L : ℝ, 0 ≤ L → Slope f L →
      a ≤ (m - J (rawField G f)) * (1+L)^2 := by
  have e : sliceBox d H univ = {f | Box H f} := by ext; simp [sliceBox]
  have h := translation_gap_closed hH hG isClosed_univ J
    (by rwa [e]) (m := m) (by rw [e]; exact hmax) (by rw [e]; exact curved)
  rw [e] at h
  exact h

theorem translation_gap_fixed_mass (hH : 0 < H) (hG : W11 G D) (μ : ℝ)
    (J : Signal d → ℝ)
    (hJ : ContinuousOn J (rawField G '' {f | Box H f ∧ (∫ x, f x) = μ})) {m : ℝ}
    (hmax : ∀ f, Box H f → (∫ x, f x) = μ → J (rawField G f) ≤ m)
    (curved : ∀ f, Box H f → (∫ x, f x) = μ → J (rawField G f) = m →
      ContDiffAt ℝ 2 J (rawField G f) ∧
      ∃ i, 0 < bend J (rawField G f) (rawField (D i) f)) :
    ∃ a > 0, ∀ f, Box H f → (∫ x, f x) = μ → ∀ L : ℝ, 0 ≤ L → Slope f L →
      a ≤ (m - J (rawField G f)) * (1+L)^2 := by
  obtain ⟨a,ha,h⟩ := translation_gap_closed hH hG (isClosed_singleton (x := μ)) J hJ
    (m := m) (fun f hf => hmax f hf.1 hf.2) (fun f hf => curved f hf.1 hf.2)
  exact ⟨a,ha,fun f hf he => h f ⟨hf,he⟩⟩


private theorem partial_norm {v w : Signal d} {i : Fin d} (h : Partial v i w) :
    HasDerivAt (fun s : ℝ => shift (axis i s) v) w 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero,Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hc : Continuous (fun s : ℝ => shift (axis i s) (w)) :=
    (continuous_shift (w)).comp ((axis_continuous i).comp (by fun_prop))
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) (ε/2) (by positivity)
  refine ⟨δ,hδ,fun s hs hsd => ?_⟩
  have hs' : s ≠ 0 := hs
  rw [zero_add,AddCircle.coe_zero,axis_zero,shift_zero]
  apply (ContinuousMap.dist_lt_iff hε).mpr
  intro x
  let f := fun t : ℝ => v (x + axis i t) - t * w x
  let df := fun t : ℝ => w (x + axis i t) - w x
  have hdf (t : ℝ) : HasDerivAt f (df t) t := by
    simpa only [f,df,one_mul] using (h x t).sub ((hasDerivAt_id' t).mul_const (w x))
  have hb (t : ℝ) (ht : t ∈ Metric.ball (0:ℝ) δ) : ‖df t‖ ≤ ε/2 := by
    have e := (ContinuousMap.dist_lt_iff (by positivity : 0 < ε/2)).mp (hd ht) x
    simpa [df,dist_eq_norm] using e.le
  have hl := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hdf t).hasDerivWithinAt) hb (convex_ball _ _)
    (Metric.mem_ball_self hδ) (show s ∈ Metric.ball (0:ℝ) δ from hsd)
  simp only [f,AddCircle.coe_zero,axis_zero,add_zero,zero_mul,sub_zero] at hl
  rw [Real.dist_eq,ContinuousMap.smul_apply,ContinuousMap.sub_apply,shift_apply,smul_eq_mul]
  have he : s⁻¹ * (v (x + axis i s) - v x) - w x =
      s⁻¹ * (v (x + axis i s) - s * w x - v x) := by field_simp; ring
  rw [he,abs_mul,abs_inv]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [inv_mul_le_iff₀ (abs_pos.mpr hs'),mul_comm |s|]
  exact hl


theorem w11_of_smooth {v : Signal d} {w : Fin d → Signal d} (h : Smooth1 v w) :
    W11 (embed v) (fun i => embed (w i)) := by
  intro i φ ψ hp
  have ha := (pairing φ).hasFDerivAt.comp_hasDerivAt 0
    (embed.hasFDerivAt.comp_hasDerivAt 0 (h i))
  have hb := (WeakDual.toNormedDual (charge (embed v))).hasFDerivAt.comp_hasDerivAt 0
    ((partial_norm hp).scomp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg (by simp))
  have he (s : ℝ) : pairing φ (embed (shift (axis i s) v)) =
      charge (embed v) (shift (axis i ((-s : ℝ) : UnitAddCircle)) φ) := by
    rw [← turn_embed,pairing_turn]
    simp [axis,Pi.single_neg]
  have hd := ha.unique (hb.congr_of_eventuallyEq (Eventually.of_forall he))
  change pairing φ (embed (w i)) = charge (embed v) ((-1:ℝ) • ψ) at hd
  rw [pairing_eq,map_smul,smul_eq_mul,neg_one_mul,charge_apply (L1.integrable_coeFn _),
    charge_apply (L1.integrable_coeFn _)] at hd
  rw [hd, neg_neg]


theorem compact_rough_fields (hH : 0 ≤ H) {P : Set ℝ} (hP : IsClosed P) (G : Kernel d) :
    IsCompact (rawField G '' sliceBox d H P) := by
  have sub : source '' sliceBox d H P ⊆ sourceBall (Kernel d) H := by
    rw [source_slice hH]
    exact inter_subset_left
  have h := (compact_slice hH hP).image_of_continuousOn ((rough_cont hH G).mono sub)
  rw [image_image] at h
  exact h

/-- Version with attainment. The allowed masses need only contain a value in [0,H]. -/
theorem maximum_gap (hH : 0 < H) (hG : W11 G D) {P : Set ℝ} (hP : IsClosed P)
    (hne : (P ∩ Icc 0 H).Nonempty)
    (J : Signal d → ℝ) (hJ : ContinuousOn J (rawField G '' sliceBox d H P))
    (curved : ∀ f ∈ sliceBox d H P, IsMaxOn J (rawField G '' sliceBox d H P) (rawField G f) →
      ContDiffAt ℝ 2 J (rawField G f) ∧ ∃ i, 0 < bend J (rawField G f) (rawField (D i) f)) :
    ∃ g ∈ sliceBox d H P, IsMaxOn J (rawField G '' sliceBox d H P) (rawField G g) ∧
    ∃ a > 0, ∀ f ∈ sliceBox d H P, ∀ L : ℝ, 0 ≤ L → Slope f L →
      a ≤ (J (rawField G g) - J (rawField G f)) * (1+L)^2 := by
  obtain ⟨u,hu,hb⟩ := hne
  have hr : (sliceBox d H P).Nonempty :=
    ⟨fun _ => u,⟨measurable_const,fun _ => hb⟩,by simpa using hu⟩
  obtain ⟨_,⟨g,hg,rfl⟩,hm⟩ :=
    (compact_rough_fields hH.le hP G).exists_isMaxOn (hr.image _) hJ
  refine ⟨g,hg,hm,translation_gap_closed hH hG hP J hJ
    (fun _ hf => hm (mem_image_of_mem _ hf)) ?_⟩
  intro f hf he
  apply curved f hf
  intro v hv
  exact (hm hv).trans_eq he.symm

end BlochApprox.ND
