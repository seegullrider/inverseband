import BlochApprox.CutoffPolynomial
import Mathlib.Analysis.Calculus.MeanValue

/-! A Bernstein bound from two modulated positive Fejér averages. -/

open MeasureTheory Set Filter
open scoped ENNReal ComplexConjugate BigOperators

noncomputable section

namespace BlochApprox.Harmonics.Bernstein

local instance instCutoffBernsteinPositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instCutoffBernsteinLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem tent_right {p : ℕ} {z : ℤ} (hz : z.natAbs ≤ p) :
    tent p ((p:ℤ)+1-z) = max 0 ((z:ℝ)/((p:ℝ)+1)) := by
  have h : 0 ≤ (((p:ℤ)+1-z : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ (p:ℤ)+1-z by omega)
  unfold tent
  rw [abs_of_nonneg h]
  congr 1
  push_cast
  field_simp

/-- Subtracting the two shifted Fejér multipliers recovers the signed
frequency on the whole cutoff interval, including its endpoints. -/
theorem tent_pair {p : ℕ} {z : ℤ} (hz : z.natAbs ≤ p) :
    ((p:ℂ)+1) * ((tent p ((p:ℤ)+1-z) : ℂ) - (tent p (-((p:ℤ)+1)-z) : ℂ)) = (z:ℂ) := by
  have hn : (-z).natAbs ≤ p := by simpa using hz
  rw [show -((p:ℤ)+1)-z = -((p:ℤ)+1-(-z)) by ring, tent_neg, tent_right hz, tent_right hn,
    Int.cast_neg, neg_div]
  have he (x : ℝ) : max 0 x - max 0 (-x) = x := by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_right hx, max_eq_left (neg_nonpos.mpr hx), sub_zero]
    · rw [max_eq_left hx, max_eq_right (neg_nonneg.mpr hx), zero_sub, neg_neg]
  rw [← Complex.ofReal_sub, he]
  push_cast
  exact mul_div_cancel₀ _ (by exact_mod_cast (show (p:ℝ)+1 ≠ 0 by positivity))

def probe (p : ℕ) (j : ℤ) (f : Cell → ℂ) (i : Bool) (x : Cell) : ℂ :=
  ∫ t, fourier (-j) t * (fejerKernel1 p t : ℂ) * f (x + axis i t) ∂circleMeasure

theorem probe_bound (p : ℕ) (j : ℤ) {f : Cell → ℂ} {M : ℝ} (h : ∀ y, ‖f y‖ ≤ M)
    (i : Bool) (x : Cell) : ‖probe p j f i x‖ ≤ M := by
  have hi := (fejerKernel1_continuous p).integrable_of_hasCompactSupport (μ := circleMeasure)
    (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ t, fejerKernel1 p t * M ∂circleMeasure := by
      refine norm_integral_le_of_norm_le (hi.mul_const M) (Eventually.of_forall fun t => ?_)
      simp only [norm_mul, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (fejerKernel1_nonneg p t)]
      exact mul_le_mul_of_nonneg_left (h _) (fejerKernel1_nonneg _ _)
    _ = M := by rw [integral_mul_const, fejerKernel1_integral, one_mul]

private theorem probe_poly (p : ℕ) (j : ℤ) (a : ℤ × ℤ → ℂ) (i : Bool) (x : Cell) :
    probe p j (poly p a) i x =
      ∑ m ∈ box p, (tent p (j-freq i m) : ℂ) * (a m * cellCharacter m x) := by
  let g (m : ℤ × ℤ) (t : UnitCircle) := fourier (-(j-freq i m)) t * (fejerKernel1 p t : ℂ)
  have hg (m : ℤ × ℤ) : Continuous (g m) :=
    (fourier _).continuous.mul (Complex.continuous_ofReal.comp (fejerKernel1_continuous _))
  have he (t : UnitCircle) (m : ℤ × ℤ) :
      fourier (-j) t * (fejerKernel1 p t : ℂ) * (a m * cellCharacter m (x + axis i t)) =
      g m t * (a m * cellCharacter m x) := by
    rw [cellCharacter_add, cellCharacter_axis]
    unfold g
    rw [show -(j-freq i m) = -j + freq i m by ring, fourier_add]
    ring
  unfold probe
  simp_rw [poly_apply, Finset.mul_sum, he]
  rw [integral_finset_sum]
  · simp only [integral_mul_const, g, fejerKernel1_moment]
  · exact fun m _ => ((hg m).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private def partialPoly (p : ℕ) (a : ℤ × ℤ → ℂ) (i : Bool) (x : Cell) : ℂ :=
  ∑ m ∈ box p, 2 * (Real.pi : ℂ) * Complex.I * (freq i m : ℂ) * (a m * cellCharacter m x)

private theorem partialPoly_eq (p : ℕ) (a : ℤ × ℤ → ℂ) (i : Bool) (x : Cell) :
    partialPoly p a i x =
      2 * (Real.pi : ℂ) * Complex.I * ((p:ℂ) + 1) *
        (probe p ((p:ℤ)+1) (poly p a) i x - probe p (-((p:ℤ)+1)) (poly p a) i x) := by
  rw [partialPoly, probe_poly, probe_poly, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  conv_rhs => rw [← sub_mul, ← mul_assoc, mul_assoc (2 * (Real.pi : ℂ) * Complex.I),
    tent_pair (freq_mem hm i)]

private theorem partialPoly_bound {p : ℕ} {a : ℤ × ℤ → ℂ} {M : ℝ}
    (h : ∀ x, ‖poly p a x‖ ≤ M) (i : Bool) (x : Cell) :
    ‖partialPoly p a i x‖ ≤ 4 * Real.pi * M * ((p : ℝ) + 1) := by
  have hn : ‖(p:ℂ) + 1‖ = (p : ℝ) + 1 := by
    simpa using (show ‖(((p:ℝ)+1 : ℝ) : ℂ)‖ = (p:ℝ)+1 by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)])
  rw [partialPoly_eq, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, hn,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
  refine le_trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (probe_bound p _ h i x) (probe_bound p _ h i x))) (by positivity)) ?_
  exact le_of_eq (by ring)

private theorem axis_deriv (p : ℕ) (a : ℤ × ℤ → ℂ) (x : Cell) (i : Bool) (s : ℝ) :
    HasDerivAt (fun t : ℝ => poly p a (x + axis i (t : UnitCircle)))
      (partialPoly p a i (x + axis i (s : UnitCircle))) s := by
  unfold partialPoly
  simp_rw [poly_apply, cellCharacter_add, cellCharacter_axis]
  apply HasDerivAt.sum
  intro m _
  have h := ((hasDerivAt_fourier 1 (freq i m) s).const_mul (cellCharacter m x)).const_mul (a m)
  convert h using 1
  push_cast
  ring

theorem poly_bernstein {M : ℝ} {p : ℕ} {a : ℤ × ℤ → ℂ}
    (h : ∀ y, ‖poly p a y‖ ≤ M) (x : Cell) (i : Bool) (s : ℝ) :
    ‖poly p a (x + axis i (s : UnitCircle)) - poly p a x‖ ≤ 4 * Real.pi * M * ((p:ℝ)+1) * |s| := by
  let f (t : ℝ) := poly p a (x + axis i (t : UnitCircle))
  let f' (t : ℝ) := partialPoly p a i (x + axis i (t : UnitCircle))
  have hd (t : ℝ) (_ : t ∈ (univ : Set ℝ)) : HasDerivWithinAt f (f' t) univ t :=
    (axis_deriv p a x i t).hasDerivWithinAt
  have hb (t : ℝ) (_ : t ∈ (univ : Set ℝ)) :
      ‖f' t‖ ≤ 4 * Real.pi * M * ((p:ℝ)+1) := partialPoly_bound h i _
  have hl := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_univ)
    (mem_univ 0) (mem_univ s)
  simpa [f, Real.norm_eq_abs] using hl

/-- Every cutoff source admits a continuous representative with a uniform
directional Lipschitz bound linear in the cutoff. -/
theorem representative {M : ℝ} {p : ℕ} (U : BoundedCellSource M) (hu : U ∈ boundedCutoff p) :
    ∃ V : C(Cell, ℝ), U.value =ᵐ[cellMeasure] V ∧ (∀ x, ‖V x‖ ≤ M) ∧
      ∀ (x : Cell) (i : Bool) (s : ℝ),
        ‖V (x + axis i (s : UnitCircle)) - V x‖ ≤ 4 * Real.pi * M * ((p : ℝ) + 1) * |s| := by
  let F := poly p (cellCoeff U.value)
  refine ⟨realPart F, ?_, ?_, ?_⟩
  · filter_upwards [poly_ae U hu] with x hx
    exact congrArg Complex.re hx
  · intro x
    change ‖(F x).re‖ ≤ M
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (poly_cap U hu x)
  · intro x i s
    change ‖(F (x + axis i (s : UnitCircle))).re - (F x).re‖ ≤ _
    rw [← Complex.sub_re, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (poly_bernstein (poly_cap U hu) x i s)

end BlochApprox.Harmonics.Bernstein

#print axioms BlochApprox.Harmonics.Bernstein.poly_bernstein
#print axioms BlochApprox.Harmonics.Bernstein.representative
