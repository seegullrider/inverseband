import BlochApprox.ND.Cutoff
import BlochApprox.CutoffBernstein

/-! A dimension-independent coordinate Bernstein bound. We use the same
two shifted Fejér probes as in the planar proof. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

open UnitAddTorus

local instance positive_period : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

def probe (p : ℕ) (j : ℤ) (f : ND.Cell d → ℂ) (i : Fin d) (x : ND.Cell d) : ℂ :=
  ∫ t, fourier (-j) t * (fejerKernel1 p t : ℂ) * f (x + axis i t) ∂circleMeasure

theorem probe_bound (p : ℕ) (j : ℤ) {f : ND.Cell d → ℂ} {M : ℝ} (h : ∀ y, ‖f y‖ ≤ M)
    (i : Fin d) (x : ND.Cell d) : ‖probe p j f i x‖ ≤ M := by
  have hi := (fejerKernel1_continuous p).integrable_of_hasCompactSupport (μ := circleMeasure)
    (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ t, fejerKernel1 p t * M ∂circleMeasure := by
      refine norm_integral_le_of_norm_le (hi.mul_const M) (Eventually.of_forall fun t => ?_)
      simp only [norm_mul, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (fejerKernel1_nonneg p t)]
      exact mul_le_mul_of_nonneg_left (h _) (fejerKernel1_nonneg _ _)
    _ = M := by rw [integral_mul_const, fejerKernel1_integral, one_mul]

private theorem probe_poly (p : ℕ) (j : ℤ) (a : GridD d → ℂ) (i : Fin d) (x : ND.Cell d) :
    probe p j (polynomial p a) i x =
      ∑ m ∈ freqBox d p, (tent p (j-m i) : ℂ) * (a m * mFourier m x) := by
  let g (m : GridD d) (t : UnitCircle) := fourier (-(j-m i)) t * (fejerKernel1 p t : ℂ)
  have hg (m : GridD d) : Continuous (g m) :=
    (fourier _).continuous.mul (Complex.continuous_ofReal.comp (fejerKernel1_continuous _))
  have he (t : UnitCircle) (m : GridD d) :
      fourier (-j) t * (fejerKernel1 p t : ℂ) * (a m * mFourier m (x + axis i t)) =
      g m t * (a m * mFourier m x) := by
    rw [char_add, char_axis]
    unfold g
    rw [show -(j-m i) = -j + m i by ring, fourier_add]
    ring
  unfold probe
  simp_rw [polynomial_apply, Finset.mul_sum, he]
  rw [integral_finset_sum]
  · simp only [integral_mul_const, g, fejerKernel1_moment]
  · exact fun m _ => ((hg m).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private def partialPoly (p : ℕ) (a : GridD d → ℂ) (i : Fin d) (x : ND.Cell d) : ℂ :=
  ∑ m ∈ freqBox d p, 2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ) * (a m * mFourier m x)

private theorem partialPoly_eq (p : ℕ) (a : GridD d → ℂ) (i : Fin d) (x : ND.Cell d) :
    partialPoly p a i x =
      2 * (Real.pi : ℂ) * Complex.I * ((p:ℂ) + 1) *
        (probe p ((p:ℤ)+1) (polynomial p a) i x - probe p (-((p:ℤ)+1)) (polynomial p a) i x) := by
  rw [partialPoly, probe_poly, probe_poly, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  conv_rhs => rw [← sub_mul, ← mul_assoc, mul_assoc (2 * (Real.pi : ℂ) * Complex.I),
    Bernstein.tent_pair (freqBox_iff.mp hm i)]

private theorem partialPoly_bound {p : ℕ} {a : GridD d → ℂ} {M : ℝ}
    (h : ∀ x, ‖polynomial p a x‖ ≤ M) (i : Fin d) (x : ND.Cell d) :
    ‖partialPoly p a i x‖ ≤ 4 * Real.pi * M * ((p : ℝ) + 1) := by
  have hn : ‖(p:ℂ) + 1‖ = (p : ℝ) + 1 := by
    simpa using (show ‖(((p:ℝ)+1 : ℝ) : ℂ)‖ = (p:ℝ)+1 by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)])
  rw [partialPoly_eq, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, hn,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
  refine le_trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (probe_bound p _ h i x) (probe_bound p _ h i x))) (by positivity)) ?_
  exact le_of_eq (by ring)

private theorem axis_deriv (p : ℕ) (a : GridD d → ℂ) (x : ND.Cell d) (i : Fin d) (s : ℝ) :
    HasDerivAt (fun t : ℝ => polynomial p a (x + axis i (t : UnitCircle)))
      (partialPoly p a i (x + axis i (s : UnitCircle))) s := by
  unfold partialPoly
  simp_rw [polynomial_apply, char_add, char_axis]
  apply HasDerivAt.sum
  intro m _
  have h := ((hasDerivAt_fourier 1 (m i) s).const_mul (mFourier m x)).const_mul (a m)
  convert h using 1
  push_cast
  ring

theorem polynomial_bernstein {M : ℝ} {p : ℕ} {a : GridD d → ℂ}
    (h : ∀ y, ‖polynomial p a y‖ ≤ M) (x : ND.Cell d) (i : Fin d) (s : ℝ) :
    ‖polynomial p a (x + axis i (s : UnitCircle)) - polynomial p a x‖ ≤ 4 * Real.pi * M * ((p:ℝ)+1) * |s| := by
  let f (t : ℝ) := polynomial p a (x + axis i (t : UnitCircle))
  let f' (t : ℝ) := partialPoly p a i (x + axis i (t : UnitCircle))
  have hd (t : ℝ) (_ : t ∈ (univ : Set ℝ)) : HasDerivWithinAt f (f' t) univ t :=
    (axis_deriv p a x i t).hasDerivWithinAt
  have hb (t : ℝ) (_ : t ∈ (univ : Set ℝ)) :
      ‖f' t‖ ≤ 4 * Real.pi * M * ((p:ℝ)+1) := partialPoly_bound h i _
  have hl := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_univ)
    (mem_univ 0) (mem_univ s)
  simpa [f, Real.norm_eq_abs] using hl


theorem cutoff_representative {p : ℕ} {U : ND.Cell d → ℝ} (hU : Admissible M U) (hu : Cutoff p U) :
    ∃ V : ND.Cell d → ℝ, Admissible M V ∧ Slope V (4 * Real.pi * M * ((p:ℝ)+1)) ∧
      ∀ G : Signal d, field G V = field G U := by
  let F := polynomial p (coeff U)
  let V := fun x => (F x).re
  have hm : Admissible M V := ⟨(Complex.continuous_re.comp F.continuous).measurable,
    fun x => (Complex.abs_re_le_norm _).trans (polynomial_cap hU hu x)⟩
  refine ⟨V,hm,?_,?_⟩
  · intro x i s
    unfold V
    rw [← Complex.sub_re,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (polynomial_bernstein (polynomial_cap hU hu) x i s)
  intro G
  ext x
  rw [field_apply hm.integrable,field_apply hU.integrable]
  apply integral_congr_ae
  filter_upwards [polynomial_ae hU hu] with y hy
  have he : V y = U y := congrArg Complex.re hy.symm
  rw [he]

end BlochApprox.ND
