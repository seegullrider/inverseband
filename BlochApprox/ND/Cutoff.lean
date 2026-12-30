import BlochApprox.ND.PlaneWave
import BlochApprox.ND.Obstruction

/-! Source bandwidth and a continuous representative, without any cutoff in
the Bloch operator. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

open UnitAddTorus

local instance cutoff_two : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩

def freqBox (d p : ℕ) : Finset (GridD d) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(p:ℤ)) (p:ℤ))

theorem freqBox_iff {j : GridD d} {p : ℕ} : j ∈ freqBox d p ↔ ∀ i, (j i).natAbs ≤ p := by
  simp only [freqBox,Fintype.mem_piFinset,Finset.mem_Icc]
  exact forall_congr' (fun i => by omega)

def coeff (U : ND.Cell d → ℝ) (j : GridD d) :=
  ∫ x, mFourier (-j) x * (U x : ℂ)

/-- All source coefficients outside the coordinate box vanish. -/
def Cutoff (p : ℕ) (U : ND.Cell d → ℝ) := ∀ j ∉ freqBox d p, coeff U j = 0

theorem char_add (m : GridD d) (x y : ND.Cell d) :
    mFourier m (x+y) = mFourier m x * mFourier m y := by
  simp [mFourier,AddCircle.toCircle_add,Circle.coe_mul,Finset.prod_mul_distrib]

theorem char_axis (m : GridD d) (i : Fin d) (t : UnitAddCircle) :
    mFourier m (axis i t) = fourier (m i) t := by
  simp only [mFourier,ContinuousMap.coe_mk]
  rw [Finset.prod_eq_single i]
  · simp [axis]
  · intro j _ hj
    simp [axis,Pi.single_eq_of_ne hj]
  · simp

def polynomial (p : ℕ) (a : GridD d → ℂ) : C(ND.Cell d,ℂ) :=
  ⟨fun x => ∑ m ∈ freqBox d p, a m * mFourier m x,
    continuous_finset_sum _ (fun m _ => continuous_const.mul (mFourier m).continuous)⟩

theorem polynomial_apply (p : ℕ) (a : GridD d → ℂ) (x : ND.Cell d) :
    polynomial p a x = ∑ m ∈ freqBox d p, a m * mFourier m x := rfl

theorem coeff_polynomial (p : ℕ) (a : GridD d → ℂ) (k : GridD d) :
    (∫ x, mFourier (-k) x * polynomial p a x) = if k ∈ freqBox d p then a k else 0 := by
  simp_rw [polynomial_apply,Finset.mul_sum,mul_left_comm (mFourier (-k) _) (a _)]
  rw [integral_finset_sum]
  · simp only [integral_const_mul,fourier_orth,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq]
  · exact fun _ _ => (continuous_const.mul ((mFourier _).continuous.mul
      (mFourier _).continuous)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable {U : ND.Cell d → ℝ} {p : ℕ}

theorem polynomial_ae (hU : Admissible M U) (hu : Cutoff p U) :
    (fun x => (U x : ℂ)) =ᵐ[volume] polynomial p (coeff U) := by
  let V := polynomial p (coeff U)
  have hm : MemLp (fun x => (U x : ℂ)) 2 volume := by
    apply MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hU.1).aestronglyMeasurable M
    exact Eventually.of_forall fun x => by simpa using hU.2 x
  have hw : hm.toLp _ = ContinuousMap.toLp 2 volume ℂ V := by
    apply fourierD.injective
    apply Subtype.ext
    funext m
    rw [fourierD_apply,fourierD_apply]
    have he : coeff U m = ∫ x, mFourier (-m) x * V x := by
      rw [coeff_polynomial]
      split
      · rfl
      · rename_i h; exact hu m h
    calc
      _ = coeff U m := by
        apply integral_congr_ae
        filter_upwards [hm.coeFn_toLp] with x hx
        rw [hx]
      _ = _ := by
        rw [he]
        apply integral_congr_ae
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume V] with x hx
        rw [hx]
  have hw' := hm.coeFn_toLp
  rw [hw] at hw'
  exact hw'.symm.trans (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume V)

theorem polynomial_cap (hU : Admissible M U) (hu : Cutoff p U) (x : ND.Cell d) :
    ‖polynomial p (coeff U) x‖ ≤ M := by
  let V := polynomial p (coeff U)
  have he : (fun y => min ‖V y‖ M) =ᵐ[volume] fun y => ‖V y‖ := by
    filter_upwards [polynomial_ae hU hu] with y hy
    apply min_eq_left
    change (U y : ℂ) = V y at hy
    rw [← hy,Complex.norm_real]
    exact hU.2 y
  have h := Measure.eq_of_ae_eq he (V.continuous.norm.min continuous_const) V.continuous.norm
  exact min_eq_left_iff.mp (congrFun h x)

end BlochApprox.ND
