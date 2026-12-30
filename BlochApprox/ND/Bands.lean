import BlochApprox.ND.Lattice
import BlochApprox.ND.Potential

/-! Ordered bands on the full form domain and their exact eigenvalue count. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

variable (B : BasisD d)

def kinetic (c : ℝ) (k : Mom d) (j : GridD d) := c * ‖freq B j + k‖^2

/-- Index 0 denotes the lowest band. Wave functions are never truncated. -/
def band (c : ℝ) (k : Mom d) (v : Signal d) (n : ℕ) :=
  frameBand volume synthesis (freq B) c k (potentialDual v) n

theorem pair (v : Signal d) (u : Modes d) :
    (⟪u, op v u⟫_ℂ).re = potentialDual v (waveDensity volume (synthesis u)) := by
  rw [op_pair,Complex.ofReal_re]

variable [NeZero d] (hc : 0 < c)
include hc

theorem band_count (k : Mom d) (v : Signal d) (n : ℕ) (t : ℝ) :
    fourierEigenCountLE (kinetic B c k) (op v) n t ↔ band B c k v n ≤ t := by
  obtain ⟨s,H,R,_,_,honto,hleft,hR,_,hcount⟩ :=
    exists_frame_operator_ordered_eq volume synthesis (potentialDual v) (op v) (pair v)
      (freq B) (freq_finite B) hc k (op_symmetric v)
  exact (fourierEigenCountLE_iff _ _ s H R honto hleft hR n t).trans (hcount n t)

theorem ground_eigen (k : Mom d) (v : Signal d) :
    ∃ u : Modes d, ‖u‖ = 1 ∧ ∀ j, (kinetic B c k j : ℂ) * u j + op v u j =
        (band B c k v 0 : ℂ) * u j := by
  obtain ⟨u,a,ho,hu⟩ := (band_count B hc k v 0 _).mpr le_rfl
  have he : band B c k v 0 = a 0 := by
    refine le_antisymm ((band_count B hc k v 0 (a 0)).mp ⟨u,a,ho,fun i => ?_⟩) (hu 0).1
    rw [show i = 0 by omega]
    exact ⟨le_rfl,(hu 0).2⟩
  rw [he]
  exact ⟨u 0,ho.1 0,(hu 0).2⟩

theorem band_comparison (k : Mom d) (v w : Signal d) (n : ℕ) (δ : ℝ)
    (h : ∀ u : Modes d, ‖u‖ = 1 → (⟪u, op v u⟫_ℂ).re ≤ (⟪u, op w u⟫_ℂ).re + δ) :
    band B c k v n ≤ band B c k w n + δ := by
  let P (_ : Unit) := k
  let M := max ‖v‖ ‖w‖
  have hM : 0 ≤ M := (norm_nonneg _).trans (le_max_left _ _)
  have hP : ∀ x y, ‖P x - P y‖ ≤ dist x y := fun x y => by simp [P]
  let D := (frameTrialData volume synthesis (freq B) (M := M) hc (norm_nonneg k) P
    (fun _ => le_rfl) hP (n+1) (freq_finite B)).toTrialData
  let i := Fin.last n
  have eq (f : Signal d) (hf : ‖f‖ ≤ M) : D.band (potentialDual f) i () = band B c k f n := by
    have hm : potentialDual f ∈ sourceBall _ M :=
      mem_sourceBall.mpr ((mem_sourceBall.mp (boundedSourceWeakDual_mem volume f
        f.continuous.measurable f.norm_coe_le_norm (norm_nonneg _))).trans hf)
    exact frameBand_eq volume synthesis (freq B) hc (norm_nonneg k) hM P
      (fun _ => le_rfl) hP (n+1) (freq_finite B) _ hm i ()
  rw [← eq v (le_max_left _ _),← eq w (le_max_right _ _)]
  apply D.band_le_add
  intro T u
  let z : Modes d := (stateVector u : Modes d)
  have hl := h z u.property
  rw [pair,pair] at hl
  change kineticForm (freq B) c k (stateVector u) + potentialDual v (waveDensity volume (synthesis z)) ≤
    kineticForm (freq B) c k (stateVector u) + potentialDual w (waveDensity volume (synthesis z)) + δ
  rw [add_assoc]
  exact add_le_add_left hl _

theorem band_lip (k : Mom d) (v w : Signal d) (n : ℕ) :
    |band B c k v n - band B c k w n| ≤ ‖v-w‖ := by
  have h (v w : Signal d) : band B c k v n ≤ band B c k w n + ‖v-w‖ := by
    apply band_comparison B hc
    intro u hu
    have he := reInner_op_le (op (v-w)) u
    have hop := ContinuousLinearMap.opNorm_le_bound (op (v-w)) (norm_nonneg _) (op_bound _)
    rw [hu,one_pow,mul_one] at he
    have hh := he.trans hop
    rw [op_sub,ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re] at hh
    linarith only [hh]
  have h' := h w v
  rw [norm_sub_rev] at h'
  rw [abs_le]
  constructor <;> linarith only [h v w,h']

theorem band_shift (k : Mom d) (v : Signal d) (a : ℝ) (n : ℕ) :
    band B c k (ContinuousMap.const (ND.Cell d) a + v) n = a + band B c k v n := by
  let w := ContinuousMap.const (ND.Cell d) a + v
  have eq (u : Modes d) (hu : ‖u‖ = 1) :
      (⟪u,op w u⟫_ℂ).re = a + (⟪u,op v u⟫_ℂ).re := by
    rw [show op w = _ from op_add _ _,ContinuousLinearMap.add_apply,op_const,inner_add_right,
      inner_smul_right,inner_self_eq_norm_sq_to_K,hu]
    simp
  have h₁ := band_comparison B hc k w v n a (fun u hu => by rw [eq u hu,add_comm])
  have h₂ := band_comparison B hc k v w n (-a) (fun u hu => by rw [eq u hu]; linarith)
  change band B c k w n = _
  linarith

theorem band_continuousOn (v : Signal d) (n : ℕ) :
    ContinuousOn (fun k => band B c k v n) (zone B) := by
  obtain ⟨R,hR,hr⟩ := zone_bounded B
  let P : zone B → Mom d := Subtype.val
  have hp : ∀ q, ‖P q‖ ≤ R := fun q => hr _ q.2
  have hl : ∀ q q', ‖P q - P q'‖ ≤ dist q q' := fun q q' => (dist_eq_norm _ _).symm.le
  let D := (frameTrialData volume synthesis (freq B) (M := ‖v‖) hc hR P hp hl (n+1)
    (freq_finite B)).toTrialData
  have eq : (fun k : zone B => band B c (P k) v n) = D.profile (potentialDual v) (Fin.last n) := by
    funext k
    exact (frameBand_eq volume synthesis (freq B) hc hR (norm_nonneg v) P hp hl (n+1)
      (freq_finite B) (potentialDual v) (boundedSourceWeakDual_mem volume v
        v.continuous.measurable v.norm_coe_le_norm (norm_nonneg _)) (Fin.last n) k).symm
  rw [continuousOn_iff_continuous_restrict]
  change Continuous (fun k : zone B => band B c (P k) v n)
  rw [eq]
  exact ContinuousMap.continuous _

end BlochApprox.ND
