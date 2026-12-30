import BlochApprox.BoundedSources
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Calculus.MeanValue

/-! Bounded inputs, normalized Haar convolution, and directional smoothness. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

noncomputable section

namespace BlochApprox.ND

abbrev Cell (d : ℕ) := UnitAddTorus (Fin d)
abbrev Signal (d : ℕ) := C(Cell d, ℝ)
abbrev Functional (d : ℕ) := WeakDual ℝ (Signal d)

variable {d : ℕ} {M : ℝ}

local instance unit_positive : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

instance haar_probability : IsProbabilityMeasure (volume : Measure (Cell d)) := ⟨by rw [volume_pi,Measure.pi_univ]; simp [AddCircle.measure_univ]⟩

def shift (a : Cell d) (v : Signal d) : Signal d :=
  ⟨fun x => v (x + a), v.continuous.comp (continuous_id.add continuous_const)⟩

@[simp] theorem shift_apply (a : Cell d) (v : Signal d) (x : Cell d) : shift a v x = v (x + a) := rfl

@[simp] theorem shift_zero (v : Signal d) : shift 0 v = v := by ext; simp

def axis (i : Fin d) (s : UnitAddCircle) : Cell d := Pi.single i s

@[simp] theorem axis_zero (i : Fin d) : axis i 0 = 0 := by simp [axis]

theorem axis_add (i : Fin d) (s t : UnitAddCircle) : axis i (s+t) = axis i s + axis i t := by
  simp [axis,Pi.single_add]

theorem axis_continuous (i : Fin d) : Continuous (axis i) := by
  refine continuous_pi (fun j => ?_)
  by_cases h : i = j
  · subst j; simpa [axis] using (continuous_id : Continuous (id : UnitAddCircle → UnitAddCircle))
  · simp [axis,Pi.single_eq_of_ne (Ne.symm h),continuous_const]

/-- Uniform coordinate derivatives of the periodic kernel. -/
def Smooth1 (G : Signal d) (G' : Fin d → Signal d) : Prop :=
  ∀ i, HasDerivAt (fun s : ℝ => shift (axis i s) G) (G' i) 0

/-- Continuous uniform derivatives through order two. -/
def Smooth2 (G : Signal d) : Prop :=
  ∃ G', Smooth1 G G' ∧ ∀ i, ∃ H, Smooth1 (G' i) H

/-- Coordinate Lipschitz bound on the periodic lift. -/
def Slope (f : Cell d → ℝ) (L : ℝ) : Prop :=
  ∀ (x : Cell d) (i : Fin d) (s : ℝ), ‖f (x + axis i s) - f x‖ ≤ L * |s|

def test (G : Signal d) (x : Cell d) : Signal d :=
  ⟨fun y => G (x-y), G.continuous.comp (continuous_const.sub continuous_id)⟩

theorem continuous_test (G : Signal d) : Continuous (test G) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact G.continuous.comp (continuous_fst.sub continuous_snd)

theorem test_norm (G : Signal d) (x : Cell d) : ‖test G x‖ ≤ ‖G‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun y => G.norm_coe_le_norm (x-y)

/-- The smoothed field as a linear map on kernels. -/
def smooth (V : Functional d) : Signal d →L[ℝ] Signal d :=
  LinearMap.mkContinuous
    { toFun := fun G => ⟨fun x => V (test G x), V.continuous.comp (continuous_test G)⟩
      map_add' := fun G K => by
        ext x
        change V (test (G+K) x) = V (test G x) + V (test K x)
        rw [← map_add]
        rfl
      map_smul' := fun c G => by
        ext x
        change V (test (c • G) x) = c • V (test G x)
        rw [← map_smul]
        rfl }
    ‖WeakDual.toNormedDual V‖ (fun G => by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
      exact ((WeakDual.toNormedDual V).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (test_norm G x) (norm_nonneg _)))

@[simp] theorem smooth_apply (V : Functional d) (G : Signal d) (x : Cell d) :
    smooth V G x = V (test G x) := rfl

theorem smooth_continuous (hM : 0 ≤ M) (G : Signal d) :
    ContinuousOn (fun V => smooth V G) (sourceBall (Signal d) M) := by
  intro V hV
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_uniform_pairing hM (isCompact_range (continuous_test G)) hV hε]
    with W hW
  exact (ContinuousMap.dist_lt_iff hε).2 fun x => by
    rw [Real.dist_eq]
    exact hW _ (mem_range_self x)

theorem smooth_smul (c : ℝ) (V : Functional d) (G : Signal d) :
    smooth (c • V) G = c • smooth V G := by ext; rfl

theorem smooth_norm (V : Functional d) (G : Signal d) :
    ‖smooth V G‖ ≤ ‖WeakDual.toNormedDual V‖ * ‖G‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
  exact ((WeakDual.toNormedDual V).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (test_norm G x) (norm_nonneg _))

theorem smooth_shift (V : Functional d) (G : Signal d) (a : Cell d) :
    smooth V (shift a G) = shift a (smooth V G) := by
  ext x
  simp only [shift_apply, smooth_apply]
  congr 1
  ext y
  change G (x-y+a) = G (x+a-y)
  rw [sub_add_eq_add_sub]

theorem smooth_deriv (V : Functional d) {G : Signal d} {G' : Fin d → Signal d}
    (h : Smooth1 G G') : Smooth1 (smooth V G) (fun i => smooth V (G' i)) := by
  intro i
  simp_rw [← smooth_shift]
  exact (smooth V).hasFDerivAt.comp_hasDerivAt _ (h i)

end BlochApprox.ND
