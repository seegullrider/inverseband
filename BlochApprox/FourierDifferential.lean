import BlochApprox.BlochSobolev
import BlochApprox.RealSpaceGaussian

/-! On physical-coordinate plane waves, the periodic differential kinetic term
has exactly the diagonal entries used by the full Bloch operator. -/

open scoped BigOperators InnerProductSpace

noncomputable section

namespace BlochApprox.Harmonics

private def linePhase (s b : ℝ) (t : ℝ) : ℂ :=
  Complex.exp (((s : ℂ) + (t : ℂ) * (b : ℂ)) * Complex.I)

private theorem linePhase_hasDerivAt (s b t : ℝ) :
    HasDerivAt (linePhase s b) (Complex.I * (b : ℂ) * linePhase s b t) t := by
  have h := ((((hasDerivAt_id (t : ℂ)).mul_const (b : ℂ)).const_add (s : ℂ)).mul_const
    Complex.I).cexp
  unfold linePhase
  simpa only [id_eq, one_mul, mul_one, mul_comm, mul_left_comm, mul_assoc] using h.comp_ofReal

def covariantLine (k : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  -Complex.I * deriv f t + (k : ℂ) * f t

private theorem covariantLine_phase (s b k t : ℝ) :
    covariantLine k (linePhase s b) t = ((k + b : ℝ) : ℂ) * linePhase s b t := by
  rw [covariantLine, (linePhase_hasDerivAt s b t).deriv, Complex.ofReal_add]
  linear_combination -((b : ℂ) * linePhase s b t) * Complex.I_sq

private theorem covariantLine_sq_phase (s b k t : ℝ) :
    covariantLine k (covariantLine k (linePhase s b)) t =
      ((k + b : ℝ) : ℂ) ^ 2 * linePhase s b t := by
  rw [show covariantLine k (linePhase s b) = fun q => ((k + b : ℝ) : ℂ) *
    linePhase s b q from funext (covariantLine_phase s b k)]
  unfold covariantLine
  rw [((linePhase_hasDerivAt s b t).const_mul ((k + b : ℝ) : ℂ)).deriv]
  push_cast
  linear_combination -(((k : ℂ) + (b : ℂ)) * (b : ℂ) * linePhase s b t) * Complex.I_sq

def coordinateDirection (i : Fin 2) : Momentum :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm (Pi.single i 1)

private theorem coordinateDirection_inner (G : Momentum) (i : Fin 2) :
    ⟪G, coordinateDirection i⟫_ℝ = G i := by
  simp [coordinateDirection, PiLp.inner_apply, Pi.single_apply, Finset.sum_ite_eq']

/-- The real-space kinetic action on each reciprocal-lattice plane wave. -/
theorem planeWave_covariant_laplacian (B : Momentum ≃L[ℝ] Momentum)
    (m : ℤ × ℤ) (r k : Momentum) (c : ℝ) :
    let G := reciprocalVector B ![m.1, m.2]
    let ψ := fun x => cellCharacter m (cellProjection B x)
    (c : ℂ) * (∑ i : Fin 2, covariantLine (k i)
      (covariantLine (k i) (fun t => ψ (r + t • coordinateDirection i))) 0) =
      ((c * ‖G + k‖ ^ 2 : ℝ) : ℂ) * ψ r := by
  dsimp only
  let G := reciprocalVector B ![m.1, m.2]
  have he (i : Fin 2) : (fun t : ℝ => cellCharacter m
      (cellProjection B (r + t • coordinateDirection i))) = linePhase ⟪G, r⟫_ℝ (G i) := by
    funext t
    rw [cellCharacter_projection, linePhase, inner_add_right, real_inner_smul_right,
      coordinateDirection_inner]
    push_cast
    congr 1
    ring
  simp_rw [he, covariantLine_sq_phase]
  have hn : (∑ i : Fin 2, (((k i + G i : ℝ) : ℂ) ^ 2)) = ((‖G + k‖ ^ 2 : ℝ) : ℂ) := by
    rw [PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.ofReal_pow, Complex.ofReal_inj, Real.norm_eq_abs, sq_abs]
    exact congrArg (fun x : ℝ => x ^ 2) (add_comm _ _)
  simp only [linePhase, Complex.ofReal_zero, zero_mul, add_zero]
  rw [← Finset.sum_mul, hn, cellCharacter_projection, Complex.ofReal_mul, mul_assoc]
  congr 2
  congr 1
  exact mul_comm _ _

end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.planeWave_covariant_laplacian
