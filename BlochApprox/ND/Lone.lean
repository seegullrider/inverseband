import BlochApprox.ND.Obstruction
import BlochApprox.ND.Regularity

/-! Translation of integrable kernels and separation by continuous tests. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators

noncomputable section
namespace BlochApprox.ND
variable {d : ℕ} {H : ℝ}
local instance : Fact (1 ≤ (1:ℝ≥0∞)) := ⟨le_rfl⟩

abbrev Kernel (d : ℕ) := Lp ℝ 1 (volume : Measure (Cell d))

def embed : Signal d →L[ℝ] Kernel d := ContinuousMap.toLp 1 volume ℝ

theorem dense_embed : DenseRange (embed (d := d)) :=
  ContinuousMap.toLp_denseRange ℝ volume ℝ (by simp : (1:ℝ≥0∞) ≠ ⊤)

def turn (a : Cell d) : Kernel d →ₗᵢ[ℝ] Kernel d :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_add_right volume a)

theorem turn_ae (G : Kernel d) (a : Cell d) :
    ⇑(turn a G) =ᵐ[volume] fun x => G (x+a) :=
  Lp.coeFn_compMeasurePreserving _ _

theorem turn_zero (G : Kernel d) : turn 0 G = G := by
  apply Lp.ext
  simpa using turn_ae G 0

theorem turn_embed (g : Signal d) (a : Cell d) : turn a (embed g) = embed (shift a g) := by
  have h := ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) volume g
  apply Lp.ext
  refine (turn_ae _ _).trans ?_
  exact ((measurePreserving_add_right volume a).quasiMeasurePreserving.ae_eq_comp h).trans
    (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) volume (shift a g)).symm

theorem continuous_turn (G : Kernel d) : Continuous (fun a => turn a G) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply Metric.continuousAt_iff.mpr
  intro ε he
  obtain ⟨g,hg⟩ := dense_embed.exists_dist_lt G (show 0 < ε/3 by positivity)
  have h : Continuous (fun x => turn x (embed g)) := by
    simp_rw [turn_embed]
    exact embed.continuous.comp (continuous_shift g)
  obtain ⟨δ,hd,hc⟩ := Metric.continuousAt_iff.mp (h.continuousAt (x := a)) (ε/3) (by positivity)
  refine ⟨δ,hd,fun {x} hx => ?_⟩
  have ht := dist_triangle4 (turn x G) (turn x (embed g)) (turn a (embed g)) (turn a G)
  rw [LinearIsometry.dist_map,LinearIsometry.dist_map,dist_comm (embed g)] at ht
  exact ht.trans_lt (by linarith [hc hx])

def pairing (g : Signal d) : Kernel d →L[ℝ] ℝ :=
  WeakDual.toNormedDual (boundedSourceWeakDual volume g g.continuous.measurable g.norm_coe_le_norm)

theorem pairing_eq (g : Signal d) (G : Kernel d) :
    pairing g G = charge G g := by
  rw [charge_apply (L1.integrable_coeFn G)]
  change (∫ x, g x * G x) = _
  simp_rw [mul_comm (g _)]

theorem pairing_turn (g : Signal d) (G : Kernel d) (a : Cell d) :
    pairing g (turn a G) = charge G (shift (-a) g) := by
  rw [pairing_eq,charge_apply (L1.integrable_coeFn _),charge_apply (L1.integrable_coeFn _),
    ← integral_add_right_eq_self (fun y => G y * shift (-a) g y) a]
  apply integral_congr_ae
  filter_upwards [turn_ae G a] with x hx
  simp [hx]


theorem pairing_bound (g : Signal d) (G : Kernel d) :
    ‖pairing g G‖ ≤ ‖G‖ * ‖g‖ := by
  rw [pairing_eq,charge_apply (L1.integrable_coeFn _),L1.norm_eq_integral_norm]
  exact int_mul_le (L1.integrable_coeFn _) g

theorem pairing_separates {G : Kernel d} (h : ∀ g, pairing g G = 0) : G = 0 := by
  by_contra hn
  let ε := ‖G‖ / 4
  have he : 0 < ε := div_pos (norm_pos_iff.mpr hn) (by norm_num)
  obtain ⟨g,hg⟩ := dense_embed.exists_dist_lt G he
  let p : Signal d := ⟨fun x => g x / (|g x|+ε),
    g.continuous.div (g.continuous.abs.add continuous_const) (by intro x; positivity)⟩
  have hp : ‖p‖ ≤ 1 := by
    apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro x
    change ‖g x / (|g x|+ε)‖ ≤ _
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < |g x|+ε by positivity)]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hl : ‖embed g‖ ≤ pairing p (embed g) + ε := by
    rw [L1.norm_eq_integral_norm,pairing_eq,charge_apply (L1.integrable_coeFn _)]
    have eq : (∫ _ : Cell d, ε) = ε := by simp
    rw [← eq,← integral_add (int_mul_signal (L1.integrable_coeFn _) p) (integrable_const _)]
    apply integral_mono_ae (L1.integrable_coeFn _).norm
      ((int_mul_signal (L1.integrable_coeFn _) p).add (integrable_const _))
    filter_upwards [show ⇑(embed g) =ᵐ[volume] g from ContinuousMap.coeFn_toLp volume g] with x hx
    simp only [Pi.add_apply,hx,Real.norm_eq_abs]
    change |g x| ≤ g x * (g x / (|g x|+ε)) + ε
    field_simp
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [sq_abs (g x),abs_nonneg (g x)]
  have hb := (pairing_bound p (embed g - G)).trans
    (mul_le_of_le_one_right (norm_nonneg _) hp)
  rw [map_sub,h,sub_zero,Real.norm_eq_abs,← dist_eq_norm,dist_comm] at hb
  have ht := norm_le_norm_add_norm_sub (embed g) G
  rw [← dist_eq_norm,dist_comm] at ht
  unfold ε at *
  linarith [le_abs_self (pairing p (embed g))]

end BlochApprox.ND
