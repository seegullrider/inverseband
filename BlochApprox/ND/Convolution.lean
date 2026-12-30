import BlochApprox.ND.Cutoff
import BlochApprox.ND.Sample

/-! Positivity, mass, bandwidth and commutation for convolution of sources. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

open UnitAddTorus
variable {U : ND.Cell d → ℝ} {G K : Signal d}

theorem field_comm (K G : Signal d) (x : ND.Cell d) :
    field K G x = ∫ y, K y * G (x-y) := by
  have hi := G.continuous.integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.of_compactSpace _)
  rw [field_apply hi,← integral_sub_left_eq_self (fun y => G y * K (x-y)) volume x]
  simp only [sub_sub_cancel,mul_comm]

theorem field_admissible (hU : Admissible M U) (hK : ∀ x, 0 ≤ K x) (hn : (∫ x, K x) = 1) :
    Admissible M (field K U) := by
  refine ⟨(field K U).continuous.measurable,fun x => ?_⟩
  have hi := (test K x).continuous.integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.of_compactSpace _)
  rw [field_apply hU.integrable]
  calc
    _ ≤ ∫ y, M * K (x-y) := by
      refine norm_integral_le_of_norm_le (hi.const_mul M) (ae_of_all _ fun y => ?_)
      rw [norm_mul, Real.norm_of_nonneg (hK _)]
      exact mul_le_mul_of_nonneg_right (hU.2 y) (hK _)
    _ = M := by rw [integral_const_mul,integral_sub_left_eq_self,hn,mul_one]

theorem field_assoc (U : ND.Cell d → ℝ) (G K : Signal d) :
    field G (field K U) = field (field K G) U := by
  have hi := (field K U).continuous.integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.of_compactSpace _)
  ext x
  let F := fun z : ND.Cell d => G (x-z) • test K z
  have hF : Continuous F := (test G x).continuous.smul (continuous_test K)
  have he : (∫ z, F z) = test (field K G) x := by
    ext y
    rw [ContinuousMap.integral_apply (hF.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    change (∫ z, G (x-z) * K (z-y)) = field K G (x-y)
    rw [← integral_add_right_eq_self (fun z => G (x-z) * K (z-y)) y, field_comm]
    simp only [add_sub_cancel_right,← sub_sub]
    apply integral_congr_ae
    filter_upwards with z
    rw [sub_right_comm x z y,mul_comm]
  rw [field_apply hi]
  have h (z : ND.Cell d) : field K U z * G (x-z) = (WeakDual.toNormedDual (charge U)) (F z) := by
    unfold F
    rw [map_smul,smul_eq_mul,mul_comm]
    rfl
  simp_rw [h]
  rw [ContinuousLinearMap.integral_comp_comm _
    (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),he]
  rfl

theorem field_error (hU : Admissible M U) (G K : Signal d) :
    ‖field G (field K U) - field G U‖ ≤ M * ‖field K G - G‖ := by
  rw [field_assoc U]
  exact (congrArg norm ((smooth (charge U)).map_sub (field K G) G)).symm.le.trans
    (smooth_bound hU _)

theorem field_coeff (hU : Admissible M U) (K : Signal d) (j : GridD d) :
    coeff (field K U) j = coeff U j * coeff K j := by
  let F := fun x y => mFourier (-j) x * ((U y : ℂ) * (K (x-y) : ℂ))
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (integrable_const (M*‖K‖)).mono' ?_ (ae_of_all _ fun z => ?_)
    · have h1 : Measurable (fun z : ND.Cell d × ND.Cell d => mFourier (-j) z.1) :=
        ((mFourier _).continuous.comp continuous_fst).measurable
      have h2 : Measurable (fun z : ND.Cell d × ND.Cell d => (U z.2 : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (hU.1.comp measurable_snd)
      exact (h1.mul (h2.mul (Complex.continuous_ofReal.comp
        (K.continuous.comp (continuous_fst.sub continuous_snd))).measurable)).aestronglyMeasurable
    simp only [Function.uncurry,F,norm_mul,mFourier,ContinuousMap.coe_mk,norm_prod,
      fourier_apply,Circle.norm_coe,Finset.prod_const_one,one_mul,Complex.norm_real]
    exact mul_le_mul (hU.2 _) (K.norm_coe_le_norm _) (norm_nonneg _) ((norm_nonneg _).trans (hU.2 z.2))
  have eq (y : ND.Cell d) : (∫ x, F x y) = (mFourier (-j) y * (U y : ℂ)) * coeff K j := by
    rw [← integral_add_right_eq_self (fun x => F x y) y]
    have h (x : ND.Cell d) : F (x+y) y =
        (mFourier (-j) y * (U y : ℂ)) * (mFourier (-j) x * (K x : ℂ)) := by
      simp only [F,char_add,add_sub_cancel_right]
      ring
    simp_rw [h]
    rw [integral_const_mul,← coeff]
  have he (x : ND.Cell d) :
      mFourier (-j) x * (field K U x : ℂ) = ∫ y, F x y := by
    rw [field_apply hU.integrable,← integral_complex_ofReal,← integral_const_mul]
    simp only [F,Complex.ofReal_mul]
  simp only [coeff,he]
  rw [integral_integral_swap hi]
  simp_rw [eq]
  exact integral_mul_const _ _

theorem field_cutoff {p : ℕ} (hU : Admissible M U) (hk : Cutoff p K) :
    Cutoff p (field K U) := by
  intro j hj
  rw [field_coeff hU,hk j hj,mul_zero]

end BlochApprox.ND
