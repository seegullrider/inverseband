import BlochApprox.ND.Ground

/-! Linear averages of the first band on an arbitrary compact parameter space. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ]

theorem int_cont {E : Type*} [NormedAddCommGroup E] (v : C(K,E)) : Integrable v μ :=
  v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def avg : C(K,ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u => ∫ x, u x ∂μ
      map_add' := fun u v => integral_add (int_cont μ u) (int_cont μ v)
      map_smul' := fun a u => integral_const_mul a u }
    1 (fun u => by
      rw [one_mul]
      apply (norm_integral_le_integral_norm _).trans
      simpa using integral_mono (int_cont μ u).norm (integrable_const ‖u‖) u.norm_coe_le_norm)

def meanL : Signal d →L[ℝ] ℝ := avg volume

theorem meanL_apply (v : Signal d) : meanL v = ∫ x, v x := rfl

variable (B : BasisD d) (c : ℝ) (k : C(K,Mom d))

def observe (v : Signal d) := ∫ x, loss B c (k x) v ∂μ

variable {c} [NeZero d] (hc : 0 < c) (hk : ∀ x, k x ∈ zone B)
include hc hk

theorem loss_integrable (v : Signal d) : Integrable (fun x => loss B c (k x) v) μ :=
  ((loss_continuousOn B hc v).comp_continuous k.continuous hk).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem observe_mean (v : Signal d) : (∫ x, v x) ≤ observe μ B c k v := by
  simpa [observe] using integral_mono (integrable_const (∫ x, v x))
    (loss_integrable μ B k hc hk v) (fun x => loss_mean B hc (k x) v)

theorem observe_lip (v w : Signal d) :
    |observe μ B c k v - observe μ B c k w| ≤ ‖v-w‖ := by
  have hv := loss_integrable μ B k hc hk v
  have hw := loss_integrable μ B k hc hk w
  rw [observe,observe,← integral_sub hv hw,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  simpa using integral_mono (hv.sub hw).norm (integrable_const ‖v-w‖) (fun x =>
    loss_lip B hc (k x) v w)

theorem observe_continuous : Continuous (observe μ B c k) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro v w
  simpa only [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm] using observe_lip μ B k hc hk v w

end BlochApprox.ND
