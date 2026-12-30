import BlochApprox.ND.Cutoff
import BlochApprox.SineKernel
import BlochApprox.ND.Sample

/-! The tensor product of the positive trigonometric kernels of degree p. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

open SineKernel UnitAddTorus

local instance period_pos : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

theorem circle_volume : (volume : Measure UnitAddCircle) = circleMeasure := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp [circleMeasure]

theorem density_even (p : ℕ) (x : UnitAddCircle) : density p (-x) = density p x := by
  let w : C(UnitAddCircle,ℂ) := ∑ j ∈ SineKernel.box p, (b p j : ℂ) • fourier (j + 0)
  have he (j : ℤ) : fourier j (-x) = conj (fourier j x) := by
    rw [← fourier_neg,fourier_apply,fourier_apply,smul_neg,neg_smul]
  have hw : w (-x) = conj (w x) := by
    simp only [w,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,he,map_sum,
      map_mul,Complex.conj_ofReal]
  change ‖w (-x)‖^2 / SineKernel.mass p = ‖w x‖^2 / SineKernel.mass p
  rw [hw,RCLike.norm_conj]

def tensor (d p : ℕ) : Signal d :=
  ⟨fun x => ∏ i, density p (x i),continuous_finset_prod _ (fun i _ =>
    (continuous_density p).comp (continuous_apply i))⟩

theorem tensor_apply (p : ℕ) (x : ND.Cell d) : tensor d p x = ∏ i, density p (x i) := rfl

theorem tensor_nonneg (p : ℕ) (x : ND.Cell d) : 0 ≤ tensor d p x :=
  Finset.prod_nonneg (s := Finset.univ) (fun i _ => density_nonneg p (x i))

theorem tensor_normalized (d p : ℕ) : (∫ x, tensor d p x) = 1 := by
  have h := integral_fintype_prod_eq_prod (Fin d) (fun _ : Fin d => density p)
  simpa only [circle_volume,normalized,Finset.prod_const_one] using h

theorem tensor_coeff (p : ℕ) (m : GridD d) :
    coeff (tensor d p) m = ∏ i, (SineKernel.weight p (m i) : ℂ) := by
  have h := integral_fintype_prod_eq_prod (Fin d) (fun i => fun x : UnitAddCircle =>
    fourier (-(m i)) x * (density p x : ℂ))
  rw [coeff]
  simp only [mFourier,ContinuousMap.coe_mk,tensor_apply,Complex.ofReal_prod,Pi.neg_apply]
  simpa only [circle_volume,moment,Finset.prod_mul_distrib] using h

theorem tensor_cutoff (d p : ℕ) : Cutoff p (tensor d p) := by
  intro m hm
  rw [tensor_coeff]
  rw [freqBox_iff] at hm
  push_neg at hm
  obtain ⟨i,hi⟩ := hm
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [outside hi,Complex.ofReal_zero])

def defect1 (x : UnitAddCircle) := 1 - (fourier 1 x).re

theorem defect1_continuous : Continuous defect1 :=
  continuous_const.sub (Complex.continuous_re.comp (fourier _).continuous)

theorem defect1_nonneg (x : UnitAddCircle) : 0 ≤ defect1 x := by
  apply sub_nonneg.mpr
  exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans_eq
    (by simp only [fourier_apply,Circle.norm_coe])

theorem tensor_defect (p : ℕ) (i : Fin d) :
    (∫ x, tensor d p x * defect1 (x i)) ≤ SineKernel.factor p := by
  let f := fun j : Fin d => fun t : UnitAddCircle =>
    density p t * if j = i then defect1 t else 1
  have he (x : ND.Cell d) : tensor d p x * defect1 (x i) = ∏ j, f j (x j) := by
    simp only [tensor_apply,f,Finset.prod_mul_distrib]
    simp
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod, Finset.prod_eq_single i]
  · simp only [circle_volume,f,if_true,defect1,mul_comm (density p _),defect_integral]
    simpa using SineKernel.defect p 1
  · intro j _ hj
    simp [f,hj,circle_volume,normalized]
  · simp

end BlochApprox.ND
