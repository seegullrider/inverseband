import BlochApprox.OrderedProfiles

/-! The periodic H² operator domain in the full Fourier representation. -/

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace BlochApprox.Harmonics

variable {P : Type*} [NormedAddCommGroup P]

def periodicH2 (G : Grid → P) (v : CoeffSpace) : Prop :=
  Memℓp (fun m => ((‖G m‖ ^ 2 : ℝ) : ℂ) * v m) 2

private theorem weighted_mem_of_le {f g : Grid → ℝ}
    (hf : ∀ m, 0 ≤ f m) (hg : ∀ m, 0 ≤ g m) {A C : ℝ}
    (hle : ∀ m, f m ≤ A * g m + C) (v : CoeffSpace)
    (h : Memℓp (fun m => (g m : ℂ) * v m) 2) :
    Memℓp (fun m => (f m : ℂ) * v m) 2 := by
  let u : CoeffSpace := ⟨_, h⟩
  have hmaj := ((coeff_summable_sq u).mul_left (2 * A ^ 2)).add
    ((coeff_summable_sq v).mul_left (2 * C ^ 2))
  apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine hmaj.of_nonneg_of_le (fun _ => sq_nonneg _) fun m => ?_
  change ‖(f m : ℂ) * v m‖ ^ 2 ≤ 2 * A ^ 2 * ‖u m‖ ^ 2 + 2 * C ^ 2 * ‖v m‖ ^ 2
  have hu : ‖u m‖ = g m * ‖v m‖ := by
    change ‖(g m : ℂ) * v m‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg m)]
  have hle' := mul_le_mul_of_nonneg_right (hle m) (norm_nonneg (v m))
  rw [add_mul, mul_assoc, ← hu] at hle'
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf m)]
  have hsq := pow_le_pow_left₀ (mul_nonneg (hf m) (norm_nonneg _)) hle' 2
  nlinarith only [hsq, sq_nonneg (A * ‖u m‖ - C * ‖v m‖)]

private theorem norm_add_sq_le (x k : P) : ‖x + k‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖k‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg (x + k)) (norm_add_le x k) 2
  nlinarith only [h, sq_nonneg (‖x‖ - ‖k‖)]

theorem periodicH2_iff_kinetic (G : Grid → P) {c : ℝ} (hc : 0 < c) (k : P) (v : CoeffSpace) :
    periodicH2 G v ↔ Memℓp (fun m => ((c * ‖G m + k‖ ^ 2 : ℝ) : ℂ) * v m) 2 := by
  constructor
  · apply weighted_mem_of_le (fun m => mul_nonneg hc.le (sq_nonneg _))
      (fun m => sq_nonneg _) (A := 2 * c) (C := 2 * c * ‖k‖ ^ 2) _ v
    intro m
    have h := mul_le_mul_of_nonneg_left (norm_add_sq_le (G m) k) hc.le
    linarith only [h]
  · apply weighted_mem_of_le (fun m => sq_nonneg _) (fun m => mul_nonneg hc.le (sq_nonneg _))
      (A := 2 / c) (C := 2 * ‖k‖ ^ 2) _ v
    intro m
    have h := norm_add_sq_le (G m + k) (-k)
    rw [add_neg_cancel_right, norm_neg] at h
    rw [show 2 / c * (c * ‖G m + k‖ ^ 2) = 2 * ‖G m + k‖ ^ 2 by
      rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']]
    exact h

private theorem domain_iff_unshifted_rows (e : Grid → ℝ) (s : ℝ)
    (B : CoeffSpace →L[ℂ] CoeffSpace) (H : CoeffSpace →ₗ.[ℂ] CoeffSpace)
    (R : CoeffSpace →L[ℂ] CoeffSpace)
    (honto : ∀ u, ∃ v : H.domain, (v : CoeffSpace) = R u ∧ H v = u)
    (hleft : ∀ v : H.domain, R (H v) = v)
    (hR : ∀ u v, R u = v ↔ ∀ m, ((e m + s : ℝ) : ℂ) * v m + B v m = u m)
    (v : CoeffSpace) : v ∈ H.domain ↔ Memℓp (fun m => (e m : ℂ) * v m) 2 := by
  constructor
  · intro hv
    let w : H.domain := ⟨v, hv⟩
    let u : CoeffSpace := H w - B v - (s : ℂ) • v
    have he : (⇑u) = fun m => (e m : ℂ) * v m := by
      funext m
      have h := (hR (H w) v).1 (hleft w) m
      dsimp only [u]
      rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul]
      push_cast at h
      linear_combination -h
    rw [← he]
    exact lp.memℓp u
  · intro hv
    let w : CoeffSpace := ⟨_, hv⟩
    let u : CoeffSpace := w + B v + (s : ℂ) • v
    have he : R u = v := (hR u v).2 fun m => by
      dsimp only [u]
      rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul]
      change _ = (e m : ℂ) * v m + B v m + (s : ℂ) * v m
      push_cast
      ring
    obtain ⟨x, hx, _⟩ := honto u
    rw [← he, ← hx]
    exact x.property

/-- The operator domain is exactly periodic H², independently of k and the bounded potential. -/
theorem exists_bloch_periodicH2 (G : Grid → P)
    (hG : ∀ A : ℝ, {m : Grid | ‖G m‖ ^ 2 ≤ A}.Finite)
    {c : ℝ} (hc : 0 < c) (k : P) (U : Cell → ℝ) (hU : Measurable U)
    {M : ℝ} (hcap : ∀ x, ‖U x‖ ≤ M) :
    ∃ (s : ℝ) (H : CoeffSpace →ₗ.[ℂ] CoeffSpace) (R : CoeffSpace →L[ℂ] CoeffSpace),
      IsSelfAdjoint H ∧ IsCompactOperator R ∧
      (∀ v : CoeffSpace, v ∈ H.domain ↔ periodicH2 G v) ∧
      (∀ v : H.domain, ∀ m, H v m =
        ((c * ‖G m + k‖ ^ 2 + s : ℝ) : ℂ) * (v : CoeffSpace) m +
        coefficientMultiplication U hU hcap (v : CoeffSpace) m) ∧
      ∀ n t, eigenCountLE H s n t ↔
        fullBlochBand G c k (boundedSourceWeakDual cellMeasure U hU hcap) n ≤ t := by
  obtain ⟨s, H, R, hH, hRcomp, honto, hleft, hrows, _, hcount⟩ :=
    exists_bloch_operator_ordered_eq G hG hc k U hU hcap
  refine ⟨s, H, R, hH, hRcomp, ?_, ?_, hcount⟩
  · intro v
    exact (domain_iff_unshifted_rows _ s _ H R honto hleft hrows v).trans
      (periodicH2_iff_kinetic G hc k v).symm
  · intro v m
    exact ((hrows (H v) v).1 (hleft v) m).symm

end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.exists_bloch_periodicH2
