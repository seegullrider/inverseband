import BlochApprox.ND.Lattice

/-! Three translates inside an arbitrary positive-measure observation set.
The middle patch and its two translates may overlap. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

theorem nonorthogonal (B : BasisD d) {S : Set (Mom d)} (hs : S ∈ 𝓝 0) :
    ∃ a ∈ S, ∀ j : GridD d, j ≠ 0 → ⟪freq B j,a⟫_ℝ ≠ 0 := by
  let bad := fun j : GridD d => {a : Mom d | j ≠ 0 ∧ ⟪freq B j,a⟫_ℝ = 0}
  have hn (j : GridD d) : volume (bad j) = 0 := by
    by_cases hj : j = 0
    · simp [bad,hj]
    let L := (innerSL ℝ (freq B j)).toLinearMap
    have hp : LinearMap.ker L ≠ ⊤ := by
      intro he
      have hz : freq B j ∈ LinearMap.ker L := by rw [he]; exact Submodule.mem_top
      change ⟪freq B j,freq B j⟫_ℝ = 0 at hz
      rw [real_inner_self_eq_norm_sq] at hz
      exact (pow_ne_zero _ (norm_ne_zero_iff.mpr (freq_ne B hj))) hz
    exact measure_mono_null (fun _ ha => ha.2) (Measure.addHaar_submodule volume _ hp)
  have hp : 0 < volume (S \ ⋃ j, bad j) := by
    rw [measure_diff_null (measure_iUnion_null hn)]
    exact volume.measure_pos_of_mem_nhds hs
  obtain ⟨a,ha,ha'⟩ := nonempty_of_measure_ne_zero hp.ne'
  exact ⟨a,ha,fun j hj e => ha' (mem_iUnion.mpr ⟨j,hj,e⟩)⟩

theorem triple_measure {F U : Set (Mom d)} (hF : IsCompact F) (hf : 0 < volume F)
    (hu : volume U ≠ ∞) (hU : volume.real U < 4 * volume.real F / 3)
    (hs : F ⊆ U) (a : Mom d)
    (h₁ : (fun k => k + a) ⁻¹' F ⊆ U) (h₂ : (fun k => k + -a) ⁻¹' F ⊆ U) :
    0 < volume (F ∩ ((fun k => k + a) ⁻¹' F) ∩ ((fun k => k + -a) ⁻¹' F)) := by
  let A := (fun k => k + a) ⁻¹' F
  let C := (fun k => k + -a) ⁻¹' F
  have hA : IsCompact A := (Homeomorph.addRight a).isCompact_preimage.mpr hF
  have hC : IsCompact C := (Homeomorph.addRight (-a)).isCompact_preimage.mpr hF
  have eA : volume.real A = volume.real F := by unfold Measure.real A; rw [measure_preimage_add_right]
  have eC : volume.real C = volume.real F := by unfold Measure.real C; rw [measure_preimage_add_right]
  have e₁ := measureReal_union_add_inter (μ := volume) (s := F) hA.measurableSet
    hF.measure_lt_top.ne hA.measure_lt_top.ne
  have e₂ := measureReal_union_add_inter (μ := volume) (s := F ∩ A) hC.measurableSet
    (hF.inter hA).measure_lt_top.ne hC.measure_lt_top.ne
  have b₁ : volume.real (F ∪ A) ≤ volume.real U := measureReal_mono (union_subset hs h₁) hu
  have b₂ : volume.real ((F ∩ A) ∪ C) ≤ volume.real U :=
    measureReal_mono (union_subset (inter_subset_left.trans hs) h₂) hu
  have hp : 0 < volume.real F := ENNReal.toReal_pos hf.ne' hF.measure_lt_top.ne
  have h : 0 < volume.real (F ∩ A ∩ C) := by linarith
  exact pos_of_ne_zero (fun e => by unfold Measure.real at h; rw [e] at h; exact lt_irrefl _ h)

theorem patches (B : BasisD d) {F : Set (Mom d)} (hF : IsCompact F) (hf : 0 < volume F) :
    ∃ (P : Set (Mom d)) (a : Mom d), IsCompact P ∧ 0 < volume P ∧
      (∀ j : GridD d, j ≠ 0 → ⟪freq B j,a⟫_ℝ ≠ 0) ∧
      ∀ k ∈ P, k ∈ F ∧ k+a ∈ F ∧ k+(-a) ∈ F := by
  have hp : 0 < volume.real F := ENNReal.toReal_pos hf.ne' hF.measure_lt_top.ne
  let r := 4 * volume.real F / 3
  have hr : volume.real F < r := by unfold r; linarith
  have h : volume F < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal (hF.measure_lt_top (μ := volume)).ne]
    exact ENNReal.ofReal_lt_ofReal_iff (hp.trans hr) |>.mpr hr
  obtain ⟨U,hFU,hU,hu⟩ := hF.exists_isOpen_lt_of_lt _ h
  have hu' := hu.trans_le le_top
  have hru := (ENNReal.toReal_lt_toReal hu'.ne ENNReal.ofReal_ne_top).mpr hu
  rw [ENNReal.toReal_ofReal (hp.trans hr).le] at hru
  have small : ∀ᶠ a in 𝓝 (0 : Mom d), ∀ k ∈ F, k+a ∈ U ∧ k+(-a) ∈ U := by
    apply hF.eventually_forall_of_forall_eventually
    intro k hk
    exact ((continuous_snd.add continuous_fst).continuousAt.eventually
      (hU.mem_nhds (by simpa using hFU hk))).and
      ((continuous_snd.add continuous_fst.neg).continuousAt.eventually
        (hU.mem_nhds (by simpa using hFU hk)))
  obtain ⟨a,ha,ha'⟩ := nonorthogonal B small
  refine ⟨F ∩ ((fun k => k + a) ⁻¹' F) ∩ ((fun k => k + -a) ⁻¹' F), a,?_,?_,ha',?_⟩
  · exact (hF.inter ((Homeomorph.addRight a).isCompact_preimage.mpr hF)).inter
      ((Homeomorph.addRight (-a)).isCompact_preimage.mpr hF)
  · apply triple_measure hF hf hu'.ne hru hFU
    · intro k hk
      simpa using (ha (k+a) hk).2
    · intro k hk
      simpa using (ha (k+(-a)) hk).1
  · exact fun k hk => ⟨hk.1.1,hk.1.2,hk.2⟩

theorem interior_sample (B : BasisD d) {O : Set (Mom d)} (hO : MeasurableSet O)
    (ho : O ⊆ zone B) (hp : 0 < volume O) :
    ∃ F ⊆ O, IsCompact F ∧ 0 < volume F ∧ ∀ k ∈ F, ∀ j : GridD d, j ≠ 0 →
      ‖k‖ < ‖freq B j + k‖ := by
  let bad := {k : Mom d | ∃ j : GridD d, j ≠ 0 ∧ ‖k‖ = ‖k - freq B j‖}
  have hn : volume bad = 0 := reciprocal_ties_null B
  have hm : MeasurableSet bad := by
    simp only [bad,setOf_exists]
    apply MeasurableSet.iUnion
    intro j
    by_cases hj : j = 0
    · simp [hj]
    simpa [hj] using (isClosed_eq (continuous_norm : Continuous (fun x : Mom d => ‖x‖))
      (continuous_id.sub (continuous_const (y := freq B j))).norm).measurableSet
  have hpos : 0 < volume (O \ bad) := by rwa [measure_diff_null hn]
  obtain ⟨F,hF,hc,hf⟩ := (hO.diff hm).exists_lt_isCompact_of_ne_top
    ((measure_mono (diff_subset.trans ho)).trans_lt (zone_isCompact B).measure_lt_top).ne hpos
  refine ⟨F,hF.trans diff_subset,hc,hf,fun k hk j hj => ?_⟩
  have hle := ho (hF hk).1 (-j)
  have hne : ‖k‖ ≠ ‖k - freq B (-j)‖ := fun e =>
    (hF hk).2 ⟨-j,neg_ne_zero.mpr hj,e⟩
  simpa only [freq_neg,sub_neg_eq_add,add_comm] using hle.lt_of_ne hne

end BlochApprox.ND
