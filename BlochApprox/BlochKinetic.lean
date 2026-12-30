import BlochApprox.TorusFourier

/-! The infinite plane-wave kinetic form and its common compactness bounds. -/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace BlochApprox.Harmonics

variable {dim : ℕ}

local instance instBlochKineticLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {P : Type*} [NormedAddCommGroup P]

private theorem two_toReal_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

theorem coeff_norm_sq (v : Modes dim) : ‖v‖ ^ 2 = ∑' m, ‖v m‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum two_toReal_pos v

theorem coeff_summable_sq (v : Modes dim) : Summable (fun m => ‖v m‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp v).summable two_toReal_pos

private theorem mem_coeff_of_summable_sq {v : GridD dim → ℂ} (hv : Summable fun m => ‖v m‖ ^ 2) :
    Memℓp v 2 := by
  apply (memℓp_gen_iff two_toReal_pos).2
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hv

theorem mem_coeff_of_pointwise_le {u : GridD dim → ℂ} (v : Modes dim)
    (h : ∀ m, ‖u m‖ ≤ ‖v m‖) : Memℓp u 2 :=
  mem_coeff_of_summable_sq ((coeff_summable_sq v).of_nonneg_of_le
    (fun _ => sq_nonneg _) (fun m => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (h m)))

theorem coeff_norm_le_of_pointwise_le (u v : Modes dim)
    (h : ∀ m, ‖u m‖ ≤ ‖v m‖) : ‖u‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [coeff_norm_sq, coeff_norm_sq]
  exact (coeff_summable_sq u).tsum_le_tsum
    (fun m => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (h m)) (coeff_summable_sq v)

def mulCoeffs (r : GridD dim → ℝ) (v : Modes dim) (m : GridD dim) : ℂ := (r m : ℂ) * v m

/-- The domain of the kinetic form is the full weighted ℓ² submodule. -/
def kineticFormDomain (G : GridD dim → P) : Submodule ℂ (Modes dim) where
  carrier := {v | Memℓp (mulCoeffs (fun m => ‖G m‖) v) 2}
  zero_mem' := by
    change Memℓp (fun m => (‖G m‖ : ℂ) * (0 : Modes dim) m) 2
    simp only [lp.coeFn_zero, Pi.zero_apply, mul_zero]
    exact zero_mem_ℓp'
  add_mem' {u v} hu hv := by
    change Memℓp (mulCoeffs (fun m => ‖G m‖) (u + v)) 2
    have h : mulCoeffs (fun m => ‖G m‖) (u + v) =
        mulCoeffs (fun m => ‖G m‖) u + mulCoeffs (fun m => ‖G m‖) v := by
      funext m
      simp [mulCoeffs, lp.coeFn_add, mul_add]
    rw [h]
    exact hu.add hv
  smul_mem' c v hv := by
    change Memℓp (mulCoeffs (fun m => ‖G m‖) (c • v)) 2
    have h : mulCoeffs (fun m => ‖G m‖) (c • v) = c • mulCoeffs (fun m => ‖G m‖) v := by
      funext m
      simp only [mulCoeffs, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h]
    exact hv.const_smul c

def zeroMomentumVector (G : GridD dim → P) (v : kineticFormDomain G) : Modes dim :=
  ⟨mulCoeffs (fun m => ‖G m‖) v, v.property⟩

private theorem shifted_mem (G : GridD dim → P) (k : P) (v : kineticFormDomain G) :
    Memℓp (mulCoeffs (fun m => ‖G m + k‖) v) 2 := by
  apply mem_coeff_of_pointwise_le
    (zeroMomentumVector G v + (‖k‖ : ℂ) • (v : Modes dim))
  intro m
  change ‖(‖G m + k‖ : ℂ) * (v : Modes dim) m‖ ≤
    ‖(‖G m‖ : ℂ) * (v : Modes dim) m + (‖k‖ : ℂ) * (v : Modes dim) m‖
  rw [← add_mul, ← Complex.ofReal_add, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)

def shiftedKineticVector (G : GridD dim → P) (k : P) (v : kineticFormDomain G) : Modes dim :=
  ⟨mulCoeffs (fun m => ‖G m + k‖) v, shifted_mem G k v⟩

theorem shiftedKineticVector_apply (G : GridD dim → P) (k : P) (v : kineticFormDomain G) (m : GridD dim) :
    shiftedKineticVector G k v m = (‖G m + k‖ : ℂ) * (v : Modes dim) m := rfl

theorem shiftedKineticVector_diff_le (G : GridD dim → P) (k q : P) (v : kineticFormDomain G) :
    ‖shiftedKineticVector G k v - shiftedKineticVector G q v‖ ≤ ‖k - q‖ * ‖(v : Modes dim)‖ := by
  have h := coeff_norm_le_of_pointwise_le
    (shiftedKineticVector G k v - shiftedKineticVector G q v)
    ((‖k - q‖ : ℂ) • (v : Modes dim)) (fun m => by
      simp only [lp.coeFn_sub, Pi.sub_apply, shiftedKineticVector_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg (k - q))]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [Real.norm_eq_abs]
      calc
        _ ≤ ‖(G m + k) - (G m + q)‖ := abs_norm_sub_norm_le _ _
        _ = _ := by rw [add_sub_add_left_eq_sub])
  simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg (k - q))] using h

theorem shiftedKineticVector_zero (G : GridD dim → P) (v : kineticFormDomain G) :
    shiftedKineticVector G 0 v = zeroMomentumVector G v := by
  ext m
  simp [shiftedKineticVector_apply, zeroMomentumVector, mulCoeffs]

theorem shiftedKineticVector_norm_le (G : GridD dim → P) (k : P) (v : kineticFormDomain G) :
    ‖shiftedKineticVector G k v‖ ≤ ‖zeroMomentumVector G v‖ + ‖k‖ * ‖(v : Modes dim)‖ := by
  have h := shiftedKineticVector_diff_le G k 0 v
  rw [sub_zero, shiftedKineticVector_zero] at h
  exact (norm_le_norm_add_norm_sub' _ (zeroMomentumVector G v)).trans (add_le_add_left h _)

theorem zeroMomentumVector_norm_le (G : GridD dim → P) (k : P) (v : kineticFormDomain G) :
    ‖zeroMomentumVector G v‖ ≤ ‖shiftedKineticVector G k v‖ + ‖k‖ * ‖(v : Modes dim)‖ := by
  have h := shiftedKineticVector_diff_le G k 0 v
  rw [sub_zero, shiftedKineticVector_zero, norm_sub_rev] at h
  exact (norm_le_norm_add_norm_sub' _ (shiftedKineticVector G k v)).trans (add_le_add_left h _)

def kineticForm (G : GridD dim → P) (prefactor : ℝ) (k : P) (v : kineticFormDomain G) : ℝ :=
  prefactor * ‖shiftedKineticVector G k v‖ ^ 2

theorem kineticForm_eq_sum (G : GridD dim → P) (prefactor : ℝ) (k : P) (v : kineticFormDomain G) :
    kineticForm G prefactor k v =
      ∑' m, prefactor * ‖G m + k‖ ^ 2 * ‖(v : Modes dim) m‖ ^ 2 := by
  unfold kineticForm
  rw [coeff_norm_sq, ← tsum_mul_left]
  apply tsum_congr
  intro m
  rw [shiftedKineticVector_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), mul_pow, mul_assoc]

theorem kineticForm_mem_energyBall (G : GridD dim → P) (v : kineticFormDomain G)
    (hv : ‖(v : Modes dim)‖ ≤ 1) {B : ℝ}
    (hB : kineticForm G 1 0 v ≤ B) :
    (v : Modes dim) ∈ fourierEnergyBall (fun m => ‖G m‖ ^ 2) B := by
  refine ⟨hv, fun s => ?_⟩
  rw [kineticForm_eq_sum] at hB
  have h := (coeff_summable_sq (shiftedKineticVector G 0 v)).sum_le_tsum s
    (fun _ _ => sq_nonneg _)
  simp only [shiftedKineticVector_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), mul_pow, add_zero] at h
  simp only [one_mul, add_zero] at hB
  exact h.trans hB

end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.kineticForm_eq_sum
#print axioms BlochApprox.Harmonics.shiftedKineticVector_diff_le
#print axioms BlochApprox.Harmonics.kineticForm_mem_energyBall
