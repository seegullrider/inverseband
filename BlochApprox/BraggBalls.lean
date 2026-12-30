import BlochApprox.ResponsePatch
import BlochApprox.ResponseCore

/-! Two positive-measure momentum patches at an arbitrary reciprocal lattice.
A shortest nonzero vector need not be unique. At its Bragg midpoint the
other kinetic gaps stay separated by the shortest-vector inequality. -/

open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section
namespace BlochApprox.Harmonics.Response

private theorem bragg_sub (B : Momentum ≃L[ℝ] Momentum) (i j : Grid) :
    reciprocalVector B (i-j) = reciprocalVector B i - reciprocalVector B j := by
  unfold reciprocalVector
  rw [← map_sub B]
  congr 1
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  ext k
  simp

private theorem bragg_zero (B : Momentum ≃L[ℝ] Momentum) :
    reciprocalVector B 0 = 0 := by
  simpa using bragg_sub B 0 0

private theorem bragg_shortest (B : Momentum ≃L[ℝ] Momentum) :
    ∃ n : Grid, n ≠ 0 ∧ 0 < ‖reciprocalVector B n‖ ∧
      ∀ j : Grid, j ≠ 0 → ‖reciprocalVector B n‖ ≤ ‖reciprocalVector B j‖ := by
  let f (i : Grid) := ‖reciprocalVector B i‖^2
  let e : Grid := ![1,0]
  have he : e ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    exact one_ne_zero (α := ℤ) h0
  let S := {i : Grid | i ≠ 0 ∧ f i ≤ f e}
  have hf : S.Finite := (reciprocal_finite_sublevels B (f e)).subset fun _ h => h.2
  obtain ⟨n, hn, hm⟩ := Set.exists_min_image S f hf ⟨e, he, le_rfl⟩
  refine ⟨n, hn.1, norm_pos_iff.mpr ?_, ?_⟩
  · intro h
    unfold reciprocalVector at h
    rw [map_eq_zero_iff B B.injective] at h
    apply hn.1
    funext i
    have hi := congrArg (fun w : Momentum => w i) h
    change (n i:ℝ) = 0 at hi
    exact_mod_cast hi
  · intro j hj
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rcases le_total (f j) (f e) with h|h
    · exact hm j ⟨hj,h⟩
    · exact hn.2.trans h

private theorem bragg_zone {B : Momentum ≃L[ℝ] Momentum} {L : ℝ}
    (hmin : ∀ j : Grid, j ≠ 0 → L ≤ ‖reciprocalVector B j‖)
    {k : Momentum} (hk : ‖k‖ < L/2) : k ∈ firstBrillouinZone B := by
  intro j
  by_cases hj : j = 0
  · rw [hj, bragg_zero, sub_zero]
  · have h := norm_sub_norm_le (reciprocalVector B j) k
    rw [norm_sub_rev] at h
    linarith [hmin j hj]

private theorem bragg_patch {B : Momentum ≃L[ℝ] Momentum} {S : Set Momentum}
    (ho : IsOpen S) (hn : S.Nonempty) (hs : S ⊆ firstBrillouinZone B) :
    MeasurableSet {k : BrillouinZone B | k.val ∈ S} ∧
    0 < (brillouinMeasure B).real {k : BrillouinZone B | k.val ∈ S} := by
  refine ⟨ho.measurableSet.preimage measurable_subtype_coe, ?_⟩
  letI := brillouinMeasure_probability B
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  have hm : MeasurableEmbedding (Subtype.val : BrillouinZone B → Momentum) :=
    MeasurableEmbedding.subtype_coe (firstBrillouinZone_isClosed B).measurableSet
  have hi : Subtype.val '' {k : BrillouinZone B | k.val ∈ S} = S := by
    ext k
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · exact fun h => ⟨⟨k,hs h⟩, h, rfl⟩
  rw [brillouinMeasure, Measure.smul_apply, smul_eq_mul, hm.comap_apply, hi]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (firstBrillouinZone_isCompact B).measure_lt_top.ne)
    (ho.measure_pos volume hn).ne'

private theorem bragg_midpoint {B : Momentum ≃L[ℝ] Momentum} {n : Grid}
    (hmin : ∀ j : Grid, j ≠ 0 → ‖reciprocalVector B n‖ ≤ ‖reciprocalVector B j‖)
    {j : Grid} (hj : j ≠ 0) (hjn : j ≠ n) :
    3 * ‖reciprocalVector B n‖ / 4 ≤
      ‖reciprocalVector B j - (1/2:ℝ) • reciprocalVector B n‖ := by
  have hm := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (hmin (j-n) (sub_ne_zero.mpr hjn))
  have hj' := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hmin j hj)
  rw [bragg_sub, norm_sub_sq_real] at hm
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  nlinarith [sq_nonneg ‖reciprocalVector B n‖]

private theorem bragg_away {B : Momentum ≃L[ℝ] Momentum} {c L : ℝ} (hc : 0 < c)
    (hL : 0 < L) {k : Momentum} (hk : ‖k‖ < L/2) {j : Grid}
    (hj : 5*L/8 ≤ ‖reciprocalVector B j + k‖) :
    c * L^2 / 8 ≤ kinetic B c k j := by
  rw [kinetic, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  nlinarith [(sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hj,
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hk.le]

private theorem bragg_gap {B : Momentum ≃L[ℝ] Momentum} {c b d : ℝ} {n : Grid}
    (hn : n ≠ 0) (hb : 0 < b) (hbs : b ≤ 1/32) (hd : 0 < d) {k : Momentum}
    (hmain : d ≤ kinetic B c k n)
    (hside : ∀ j : Grid, j ≠ 0 → j ≠ n → d ≤ b * kinetic B c k j) :
    Gap (invGap B c d k) n b ∧ (∀ j ≠ 0, d ≤ kinetic B c k j) := by
  have hlow (j : Grid) (hj : j ≠ 0) : d ≤ kinetic B c k j := by
    by_cases he : j = n
    · rwa [he]
    · have h := hside j hj he
      have hp : 0 < kinetic B c k j := pos_of_mul_pos_right (hd.trans_le h) hb.le
      exact h.trans (mul_le_of_le_one_left hp.le (by linarith))
  refine ⟨⟨hn, by simp [invGap], ?_, ?_, hb.le, hbs⟩, hlow⟩
  · intro j
    by_cases hj : j = 0
    · simp [invGap, hj]
    · have hl := hlow j hj
      have hp := hd.trans_le hl
      rw [invGap, if_neg hj, abs_of_pos (div_pos hd hp)]
      exact (div_le_one hp).mpr hl
  · intro j hj hjn
    have hp := hd.trans_le (hlow j hj)
    rw [invGap, if_neg hj, abs_of_pos (div_pos hd hp)]
    exact (div_le_iff₀ hp).mpr (hside j hj hjn)

private theorem bragg_center (B : Momentum ≃L[ℝ] Momentum) (n : Grid)
    {c s : ℝ} (hL : 0 < ‖reciprocalVector B n‖) (hs : 0 < s) (hs' : s < 1/8) :
    let v := reciprocalVector B n
    let k := (s-1/2 : ℝ) • v
    ‖k‖ < ‖v‖/2 ∧ ‖k + (1/2:ℝ) • v‖ < ‖v‖/8 ∧
      kinetic B c k n = 2*s*(c*‖v‖^2) := by
  intro v k
  have hw : k + (1/2:ℝ) • v = s • v := by
    unfold k
    rw [← add_smul, sub_add_cancel]
  refine ⟨?_, ?_, ?_⟩
  · dsimp [k,v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith : s-1/2 < 0)]
    nlinarith [mul_pos hL hs]
  · rw [hw, norm_smul, Real.norm_of_nonneg hs.le]
    dsimp [v]
    nlinarith [mul_lt_mul_of_pos_right hs' hL]
  · dsimp [kinetic,k,v]
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring

/-- A patch with all nonzero modes uniformly suppressed and a patch with
one prescribed resonant mode. The scale may be chosen arbitrarily small. -/
theorem bragg_balls (B : Momentum ≃L[ℝ] Momentum) {c : ℝ} (hc : 0 < c) :
    ∃ n : Grid, n ≠ 0 ∧ ∀ b D : ℝ, 0 < b → b ≤ 1/32 → 0 < D →
      ∃ d : ℝ, 0 < d ∧ d ≤ D ∧ ∃ A S : Set (BrillouinZone B),
        MeasurableSet A ∧ MeasurableSet S ∧
        0 < (brillouinMeasure B).real A ∧ 0 < (brillouinMeasure B).real S ∧
        (∀ k ∈ A, Gap (invGap B c d k.val) n b ∧
          (∀ j ≠ 0, d ≤ kinetic B c k.val j) ∧ |invGap B c d k.val n| ≤ b) ∧
        (∀ k ∈ S, Gap (invGap B c d k.val) n b ∧
          (∀ j ≠ 0, d ≤ kinetic B c k.val j) ∧ 1/2 ≤ invGap B c d k.val n) := by
  obtain ⟨n, hn, hL, hmin⟩ := bragg_shortest B
  refine ⟨n, hn, ?_⟩
  intro b D hb hbs hD
  let v := reciprocalVector B n
  let L := ‖v‖
  change 0 < L at hL
  let s := min (b/32) (D/(2*(c*L^2)))
  have hs : 0 < s := by unfold s; positivity
  have hs₁ : s ≤ b/32 := min_le_left _ _
  have hs₂ : s * (2*(c*L^2)) ≤ D :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hs' : s < 1/8 := by linarith
  let d := (3/2)*s*(c*L^2)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ D := by unfold d; nlinarith [mul_pos hs (show 0 < c*L^2 by positivity)]
  have hdb : d ≤ b * (c * L^2 / 8) := by
    unfold d
    nlinarith [mul_le_mul_of_nonneg_right hs₁ (show 0 ≤ c*L^2 by positivity),
      show 0 < b*(c*L^2) by positivity]
  have hdc : d ≤ c * L^2 / 8 :=
    hdb.trans (mul_le_of_le_one_left (by positivity) (by linarith))
  let A := {k : Momentum | ‖k‖ < L/4}
  let S := {k : Momentum | ‖k‖ < L/2 ∧ ‖k + (1/2:ℝ) • v‖ < L/8 ∧
    d < kinetic B c k n ∧ kinetic B c k n < 2*d}
  have hao : IsOpen A := isOpen_lt continuous_norm continuous_const
  have han : A.Nonempty := ⟨0, by change ‖(0:Momentum)‖ < L/4; rw [norm_zero]; positivity⟩
  have has : A ⊆ firstBrillouinZone B := by
    intro k hk
    change ‖k‖ < L/4 at hk
    apply bragg_zone (L:=L) hmin
    linarith
  have hkc : Continuous (fun k => kinetic B c k n) := by unfold kinetic; fun_prop
  have hso : IsOpen S := (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt (continuous_id.add continuous_const).norm continuous_const).inter
      ((isOpen_lt continuous_const hkc).inter (isOpen_lt hkc continuous_const)))
  have hsn : S.Nonempty := by
    obtain ⟨hk, hk', he⟩ := bragg_center B n (c:=c) hL hs hs'
    refine ⟨(s-1/2 : ℝ) • v, hk, hk', ?_, ?_⟩
    · change d < kinetic B c ((s-1/2 : ℝ) • reciprocalVector B n) n
      rw [he]
      change d < 2*s*(c*L^2)
      unfold d
      nlinarith [mul_pos hs (show 0 < c*L^2 by positivity)]
    · change kinetic B c ((s-1/2 : ℝ) • reciprocalVector B n) n < 2*d
      rw [he]
      change 2*s*(c*L^2) < 2*d
      unfold d
      nlinarith [mul_pos hs (show 0 < c*L^2 by positivity)]
  have hss : S ⊆ firstBrillouinZone B := fun _ hk => bragg_zone (L:=L) hmin hk.1
  obtain ⟨ha, hap⟩ := bragg_patch hao han has
  obtain ⟨hu, hup⟩ := bragg_patch hso hsn hss
  refine ⟨d, hd, hd', _, _, ha, hu, hap, hup, ?_, ?_⟩
  · intro k hk
    change ‖k.val‖ < L/4 at hk
    have ht (j : Grid) (hj : j ≠ 0) : c * L^2 / 8 ≤ kinetic B c k.val j := by
      apply bragg_away hc hL (by linarith)
      have hh := norm_sub_norm_le (reciprocalVector B j) (-k.val)
      rw [norm_neg, sub_neg_eq_add] at hh
      have h : L ≤ ‖reciprocalVector B j‖ := hmin j hj
      linarith
    have hlo := hdc.trans (ht n hn)
    have hsm (j : Grid) (hj : j ≠ 0) : d ≤ b * kinetic B c k.val j :=
      hdb.trans (mul_le_mul_of_nonneg_left (ht j hj) hb.le)
    obtain ⟨hg,hl⟩ := bragg_gap hn hb hbs hd hlo (fun j hj _ => hsm j hj)
    refine ⟨hg, hl, ?_⟩
    have hp := hd.trans_le hlo
    rw [invGap, if_neg hn, abs_of_pos (div_pos hd hp)]
    exact (div_le_iff₀ hp).mpr (hsm n hn)
  · intro k hk
    rcases (show k.val ∈ S from hk) with ⟨hk, hk', hlo, hhi⟩
    have hsm (j : Grid) (hj : j ≠ 0) (hjn : j ≠ n) : d ≤ b * kinetic B c k.val j := by
      refine hdb.trans (mul_le_mul_of_nonneg_left (bragg_away hc hL hk ?_) hb.le)
      have hmid : 3*L/4 ≤ ‖reciprocalVector B j - (1/2:ℝ) • v‖ := bragg_midpoint hmin hj hjn
      have hh := norm_sub_le (reciprocalVector B j + k.val) (k.val + (1/2:ℝ) • v)
      rw [show (reciprocalVector B j + k.val) - (k.val + (1/2:ℝ) • v) =
        reciprocalVector B j - (1/2:ℝ) • v by abel] at hh
      linarith
    obtain ⟨hg,hl⟩ := bragg_gap hn hb hbs hd hlo.le hsm
    refine ⟨hg, hl, ?_⟩
    rw [invGap, if_neg hn, le_div_iff₀ (hd.trans hlo)]
    linarith

end BlochApprox.Harmonics.Response

#print axioms BlochApprox.Harmonics.Response.bragg_balls
