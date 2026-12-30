import BlochApprox.ND.Ground
import BlochApprox.ND.Obstruction

/-! Band RMS over a measurable observation set, always normalized by the
volume of the entire first zone and by the number of ordered bands. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

variable (B : BasisD d) (c : ℝ) (G : Signal d)
    (O : Set (Mom d)) (U V : ND.Cell d → ℝ)

def spectralError (n : ℕ) (k : Mom d) :=
  band B c k (field G U) n - band B c k (field G V) n

def errorSq (n : ℕ) := ∫ k in O, (spectralError B c G U V n k)^2

def rms (N : ℕ) := Real.sqrt
  ((∑ n : Fin N, errorSq B c G O U V n) / (N * volume.real (zone B)))

theorem errorSq_nonneg (n : ℕ) : 0 ≤ errorSq B c G O U V n :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem zone_real_pos : 0 < volume.real (zone B) :=
  ENNReal.toReal_pos (zone_pos B).ne' (zone_isCompact B).measure_lt_top.ne

theorem rms_formula (N : ℕ) :
    rms B c G O U V N =
    Real.sqrt (∑ n : Fin N, errorSq B c G O U V n) /
      (Real.sqrt N * Real.sqrt (volume.real (zone B))) := by
  rw [rms,Real.sqrt_div (Finset.sum_nonneg (fun (n : Fin N) _ => errorSq_nonneg B c G O U V n.val)),
    Real.sqrt_mul (by positivity)]

theorem rms_first {N : ℕ} (hN : 0 < N) :
    Real.sqrt (errorSq B c G O U V 0) ≤
      rms B c G O U V N * (Real.sqrt N * Real.sqrt (volume.real (zone B))) := by
  have hp := zone_real_pos B
  rw [rms_formula,div_mul_cancel₀ _ (by positivity)]
  apply Real.sqrt_le_sqrt
  have h := Finset.single_le_sum (f := fun n : Fin N => errorSq B c G O U V n)
    (fun (n : Fin N) _ => errorSq_nonneg B c G O U V n.val) (Finset.mem_univ (⟨0,hN⟩ : Fin N))
  exact h

variable {c O} [NeZero d] (hc : 0 < c) (ho : O ⊆ zone B)
include hc ho

theorem errorSq_bound (n : ℕ) {A : ℝ}
    (h : ∀ k ∈ zone B, |spectralError B c G U V n k| ≤ A) : errorSq B c G O U V n ≤
    A^2 * volume.real (zone B) := by
  have hint : IntegrableOn (fun k => (spectralError B c G U V n k)^2) (zone B) volume :=
    (((band_continuousOn B hc (field G U) n).sub
      (band_continuousOn B hc (field G V) n)).pow 2).integrableOn_compact (zone_isCompact B)
  have hfin := (zone_isCompact B).measure_lt_top (μ := volume)
  have ht : IntegrableOn (fun _ => A^2) (zone B) volume :=
    integrableOn_const.mpr (Or.inr hfin)
  refine le_trans (setIntegral_mono_set hint (ae_of_all _ (fun _ => sq_nonneg _))
    (ae_of_all _ ho)) ?_
  have hl := setIntegral_mono_on hint ht (zone_isCompact B).measurableSet (fun k hk => by
    have h := pow_le_pow_left₀ (abs_nonneg _) (h k hk) 2
    rw [sq_abs] at h
    exact h)
  rw [setIntegral_const,smul_eq_mul,mul_comm] at hl
  exact hl

theorem rms_bound {N : ℕ} (hN : 0 < N) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ n : Fin N, ∀ k ∈ zone B, |spectralError B c G U V n k| ≤ A) : rms B c G O U V N ≤ A := by
  have hp := zone_real_pos B
  have h := Finset.sum_le_sum (s := Finset.univ) (fun n (_ : n ∈ (Finset.univ : Finset (Fin N))) =>
    errorSq_bound B G U V hc ho n (h n))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [rms,Real.sqrt_le_iff]
  refine ⟨hA,(div_le_iff₀ (by positivity)).mpr ?_⟩
  exact h.trans_eq (by ring)

theorem rms_le {N : ℕ} (hN : 0 < N) : rms B c G O U V N ≤ ‖field G U - field G V‖ :=
  rms_bound B G U V hc ho hN (norm_nonneg _)
    (fun n k _ => band_lip B hc k (field G U) (field G V) n)

end BlochApprox.ND
