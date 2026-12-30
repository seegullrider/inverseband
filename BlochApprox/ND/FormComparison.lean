import BlochApprox.ND.RayleighKernel
import BlochApprox.ND.BandDistance

/-! For a prescribed finite band count the variational problem admits a
common bound on the kinetic energy of the relevant unit trial states. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

variable [NeZero d] (B : BasisD d) (hc : 0 < c)

include hc

theorem bounded_comparison {A : ℝ} (hA : 0 ≤ A) (N : ℕ) :
    ∃ R ≥ 0, ∀ (n : Fin N) (k : Mom d), k ∈ zone B →
      ∀ (v w : Signal d) (δ : ℝ), ‖v‖ ≤ A → ‖w‖ ≤ A →
        (∀ u : Domain B, ‖(u : Modes d)‖ = 1 → ‖zeroMomentumVector (freq B) u‖ ≤ R →
          expect u v ≤ expect u w + δ) →
        band B c k v n ≤ band B c k w n + δ := by
  obtain ⟨r,hr,hk⟩ := zone_bounded B
  let P : zone B → Mom d := Subtype.val
  have hp : ∀ k, ‖P k‖ ≤ r := fun k => hk _ k.2
  have hl : ∀ k k', ‖P k - P k'‖ ≤ dist k k' := fun k k' => (dist_eq_norm _ _).symm.le
  let F := frameTrialData volume synthesis (freq B) (M := A) hc hr P hp hl N (freq_finite B)
  let D := F.toTrialData
  refine ⟨Real.sqrt F.coefficientBound,Real.sqrt_nonneg _,?_⟩
  intro n k hs v w δ hv hw h
  let q : zone B := ⟨k,hs⟩
  have eq (f : Signal d) (hf : ‖f‖ ≤ A) : D.band (potentialDual f) n q = band B c k f n := by
    have hm : potentialDual f ∈ sourceBall _ A :=
      mem_sourceBall.mpr ((mem_sourceBall.mp (boundedSourceWeakDual_mem volume f
        f.continuous.measurable f.norm_coe_le_norm (norm_nonneg _))).trans hf)
    exact frameBand_eq volume synthesis (freq B) hc hr hA P hp hl N (freq_finite B) _ hm n q
  rw [← eq v hv,← eq w hw]
  apply D.band_le_add
  intro T u
  have hb : ‖zeroMomentumVector (freq B) (stateVector u)‖ ≤ Real.sqrt F.coefficientBound := by
    apply Real.le_sqrt_of_sq_le
    exact pow_le_pow_left₀ (norm_nonneg _) (T.property u) 2
  let z : Modes d := (stateVector u : Modes d)
  have he := h (stateVector u) u.property hb
  rw [expect_apply,expect_apply,pair,pair] at he
  change kineticForm (freq B) c k (stateVector u) + potentialDual v (waveDensity volume (synthesis z)) ≤
    kineticForm (freq B) c k (stateVector u) + potentialDual w (waveDensity volume (synthesis z)) + δ
  rw [add_assoc]
  exact add_le_add_left he _

open SineKernel

/-- With N fixed, first derivatives of the smoothing kernel suffice.
The constant may depend on N, the kinetic coefficient and the lattice. -/
theorem first_order_upper {G : Signal d} {G' : Fin d → Signal d}
    (hM : 0 < M) (hG : Smooth1 G G') {N : ℕ} (hN : 0 < N) :
    ∃ C > 0, ∀ p : ℕ, ∀ V : ND.Cell d → ℝ, Admissible M V →
      ∃ U, Admissible M U ∧ Cutoff p U ∧ ∀ O ⊆ zone B,
        rms B c G O U V N ≤ C / ((p:ℝ)+2)^2 := by
  obtain ⟨R,hR,h⟩ := bounded_comparison B hc (show 0 ≤ M * ‖G‖ by positivity) N
  let L := M * ‖G'‖
  have hL : 0 ≤ L := by unfold L; positivity
  let A := (d:ℝ) * (waveFactor B * R * L)
  have hA : 0 ≤ A := by unfold A; have := waveFactor_nonneg B; positivity
  refine ⟨A*Real.pi^2/2+1,by positivity,fun p V hV => ?_⟩
  let U := field (tensor d p) V
  have hU : Admissible M U :=
    field_admissible hV (tensor_nonneg p) (tensor_normalized d p)
  refine ⟨U,hU,field_cutoff hV (tensor_cutoff d p),fun O ho => ?_⟩
  have hl (u : Domain B) (hu : ‖(u : Modes d)‖ = 1)
      (hr : ‖zeroMomentumVector (freq B) u‖ ≤ R) :
      |expect u (field G U) - expect u (field G V)| ≤ A * factor p := by
    rw [← Real.norm_eq_abs,show field G U = field (tensor d p) (field G V) from field_swap G _ _]
    exact rayleigh_jackson B u hu hL hr (convolved_slope hG hV) p
  have hδ : 0 ≤ A * factor p := by unfold factor; positivity
  refine (rms_bound B G _ V hc ho hN hδ (fun n k hk => ?_)).trans ?_
  · have h₁ := h n k hk _ _ _ (smooth_bound hU G) (smooth_bound hV G)
      (fun u hu hr => sub_le_iff_le_add'.mp (abs_le.mp (hl u hu hr)).2)
    have h₂ := h n k hk _ _ _ (smooth_bound hV G) (smooth_bound hU G)
      (fun u hu hr => sub_le_iff_le_add'.mp (abs_le.mp ((abs_sub_comm _ _).trans_le (hl u hu hr))).2)
    unfold spectralError field
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂]
  · rw [show A * factor p = (A*Real.pi^2/2)/((p:ℝ)+2)^2 by unfold factor; field_simp]
    exact div_le_div_of_nonneg_right (lt_add_one _).le (sq_nonneg _)

end BlochApprox.ND
