import BlochApprox.ND.Disjoint
import BlochApprox.ND.SlopeLaw

/-! Ordinary Lebesgue averages on the central set and the union of its
two disjoint translates. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

def windowMean (P : Set (Mom d)) (f : Mom d → ℝ) :=
  (volume.real P)⁻¹ * ∫ x in P, f x

def firstAverage (B : BasisD d) (c : ℝ) (G : Signal d)
    (P : Set (Mom d)) (U : ND.Cell d → ℝ) :=
  windowMean P (fun k => band B c k (field G U) 0)

variable {P : Set (Mom d)} (hP : IsCompact P)

include hP

theorem moved_mean (a : Mom d) (f : Mom d → ℝ) :
    windowMean (moved P a) f = ∫ t : P, f (t.val+a) ∂patchProb P := by
  have he := (measurePreserving_add_right (volume : Measure (Mom d)) a).setIntegral_image_emb
    (MeasurableEquiv.addRight a).measurableEmbedding f P
  rw [windowMean,patchProb,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,
    integral_subtype_comap hP.measurableSet (fun k => f (k+a)),measureReal_def,moved_volume]
  exact congrArg _ he

theorem wings_mean {a : Mom d} (hd : Disjoint (moved P a) (moved P (-a)))
    {F : Set (Mom d)} (hF : moved P a ∪ moved P (-a) ⊆ F) {f : Mom d → ℝ}
    (hf : IntegrableOn f F volume) :
    windowMean (moved P a) f + windowMean (moved P (-a)) f =
      2 * windowMean (moved P a ∪ moved P (-a)) f := by
  have h₁ := moved_compact hP a
  have h₂ := moved_compact hP (-a)
  unfold windowMean
  rw [setIntegral_union hd h₂.measurableSet (hf.mono_set (subset_union_left.trans hF))
    (hf.mono_set (subset_union_right.trans hF)),measureReal_union hd h₂.measurableSet
      h₁.measure_lt_top.ne h₂.measure_lt_top.ne]
  simp only [measureReal_def,moved_volume,← two_mul,mul_inv_rev]
  ring

variable [NeZero d] (B : BasisD d) {G : Signal d} (hc : 0 < c) (hg : (∫ x, G x) = 1)

include hc hg in
theorem observation_diff (hp : 0 < volume P) {a : Mom d} (hk : moved P a ⊆ zone B)
    {U V : ND.Cell d → ℝ} (hU : Admissible M U) (hV : Admissible M V) :
    observe (patchProb P) B c (translated (patchMap P) a) (field G (fun x => M - U x)) -
    observe (patchProb P) B c (translated (patchMap P) a) (field G (fun x => M - V x)) =
      firstAverage B c G (moved P a) V - firstAverage B c G (moved P a) U := by
  letI : CompactSpace P := isCompact_iff_compactSpace.mp hP
  letI : IsProbabilityMeasure (patchProb P) := patch_probability hP hp
  let k := translated (patchMap P) a
  have hz : ∀ x, k x ∈ zone B := fun x => hk ⟨x,x.2,rfl⟩
  have hi (W : ND.Cell d → ℝ) :
      Integrable (fun t : P => band B c (t.val+a) (field G W) 0) (patchProb P) :=
    ((band_continuousOn B hc (field G W) 0).comp_continuous k.continuous hz).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold firstAverage observe
  rw [moved_mean hP,moved_mean hP,← integral_sub (hi V) (hi U),
    ← integral_sub (loss_integrable _ B k hc hz _) (loss_integrable _ B k hc hz _)]
  exact integral_congr_ae (ae_of_all _ (fun t => by
    dsimp only
    rw [loss_shift B hc hg M _ hU.integrable,loss_shift B hc hg M _ hV.integrable,
      sub_sub_sub_cancel_left]
    rfl))

end BlochApprox.ND
