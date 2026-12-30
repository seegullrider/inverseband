import BlochApprox.ND.Gap
import BlochApprox.ND.PlaneWave
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The free reduced resolvent, uniformly bounded across a momentum patch.
We extend the reciprocal weights away from the patch by clipping gaps at δ. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

variable (B : BasisD d) (c : ℝ) {δ : ℝ} (hδ : 0 < δ)

def weight (δ : ℝ) (k : Mom d) (j : GridD d) :=
  if j = 0 then 0 else (max δ (gap B c k j))⁻¹

theorem weight_eq {k : Mom d} (hk : Separated B c k δ) {j : GridD d} (hj : j ≠ 0) :
    weight B c δ k j = (gap B c k j)⁻¹ := by
  rw [weight,if_neg hj,max_eq_right (hk j hj)]

include hδ

theorem weight_bound (k : Mom d) (j : GridD d) : |weight B c δ k j| ≤ δ⁻¹ := by
  unfold weight
  split
  · rw [abs_zero]; positivity
  · rw [abs_of_pos (by positivity)]
    exact inv_anti₀ hδ (le_max_left _ _)

theorem weight_continuous (j : GridD d) : Continuous (fun k => weight B c δ k j) := by
  by_cases h : j = 0
  · simp [h,weight,continuous_const]
  simp only [weight,h,if_false]
  exact (continuous_const.max (gap_continuous B c j)).inv₀ (fun _ => (by positivity))

theorem weighted_bound (k : Mom d) (u : Modes d) (j : GridD d) :
    ‖mulCoeffs (weight B c δ k) u j‖ ≤ ‖((δ⁻¹:ℝ):ℂ) • u j‖ := by
  rw [mulCoeffs,smul_eq_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
  exact mul_le_mul_of_nonneg_right (weight_bound B c hδ k j) (norm_nonneg _)

def reduced (k : Mom d) : Op d :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨mulCoeffs (weight B c δ k) u,
        mem_coeff_of_pointwise_le (((δ⁻¹:ℝ):ℂ) • u) (weighted_bound B c hδ k u)⟩
      map_add' := fun u v => by
        apply Subtype.ext
        funext j
        change (weight B c δ k j : ℂ) * (u j + v j) = (weight B c δ k j : ℂ) * u j + (weight B c δ k j : ℂ) * v j
        exact mul_add _ _ _
      map_smul' := fun a u => by
        apply Subtype.ext
        funext j
        change (weight B c δ k j : ℂ) * (a * u j) = a * ((weight B c δ k j : ℂ) * u j)
        exact mul_left_comm _ _ _ }
    δ⁻¹ (fun u => by
      have h : ‖((δ⁻¹:ℝ):ℂ) • u‖ = δ⁻¹ * ‖u‖ := by
        rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      refine le_trans ?_ h.le
      exact coeff_norm_le_of_pointwise_le _ _ (weighted_bound B c hδ k u))

theorem reduced_apply (k : Mom d) (u : Modes d) (j : GridD d) :
    reduced B c hδ k u j = (weight B c δ k j : ℂ) * u j := rfl

theorem reduced_bound (k : Mom d) (u : Modes d) : ‖reduced B c hδ k u‖ ≤ δ⁻¹ * ‖u‖ := by
  rw [← Real.norm_of_nonneg (inv_nonneg.mpr hδ.le),← Complex.norm_real,← norm_smul]
  exact coeff_norm_le_of_pointwise_le _ _ (weighted_bound B c hδ k u)

@[simp] theorem reduced_zero (k : Mom d) (u : Modes d) : reduced B c hδ k u 0 = 0 := by
  simp [reduced_apply,weight]

theorem reduced_strong (u : Modes d) :
    Continuous (fun k => reduced B c hδ k u) := by
  rw [continuous_iff_continuousAt]
  intro k
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let Z := fun x : Mom d => reduced B c hδ x u - reduced B c hδ k u
  let b := fun j => (2 * δ⁻¹)^2 * ‖u j‖^2
  have hb : Summable b := (coeff_summable_sq u).mul_left _
  have E (x : Mom d) (j : GridD d) :
      Z x j = ((weight B c δ x j - weight B c δ k j : ℝ) : ℂ) * u j := by
    simp [Z,lp.coeFn_sub,reduced_apply,sub_mul]
  have cts (j : GridD d) : Continuous (fun x => ‖Z x j‖ ^ 2) := by
    simp_rw [E]
    exact (((Complex.continuous_ofReal.comp ((weight_continuous B c hδ j).sub
      continuous_const)).mul continuous_const).norm.pow 2)
  have lim : Tendsto (fun x => ∑' j, ‖Z x j‖ ^ 2) (𝓝 k) (𝓝 (∑' j, ‖Z k j‖ ^ 2)) := by
    apply tendsto_tsum_of_dominated_convergence hb (fun j => (cts j).tendsto k)
    filter_upwards with x j
    rw [Real.norm_of_nonneg (sq_nonneg _),E,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_left₀ (abs_nonneg _)
    have h := abs_sub (weight B c δ x j) (weight B c δ k j)
    linarith only [h,weight_bound B c hδ x j,weight_bound B c hδ k j]
  simp_rw [← coeff_norm_sq] at lim
  have hz : Z k = 0 := sub_self _
  simpa only [hz,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Real.sqrt_zero,
    Real.sqrt_sq (norm_nonneg _)] using lim.sqrt

theorem reduced_continuous {X : Type*} [TopologicalSpace X] {k : X → Mom d}
    {u : X → Modes d} (hk : Continuous k) (hu : Continuous u) :
    Continuous (fun x => reduced B c hδ (k x) (u x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have h1 : Tendsto (fun y => reduced B c hδ (k y) (u y - u x)) (𝓝 x) (𝓝 0) := by
    apply squeeze_zero_norm (fun y => reduced_bound B c hδ (k y) (u y-u x))
    have h2 := (continuous_const.mul ((hu.sub (continuous_const (y := u x))).norm) :
      Continuous (fun y => δ⁻¹ * ‖u y-u x‖)).tendsto x
    simpa using h2
  have h2 := ((reduced_strong B c hδ (u x)).comp hk).tendsto x
  simpa [Function.comp_def] using h1.add h2

end BlochApprox.ND
