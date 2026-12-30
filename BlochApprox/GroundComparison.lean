import BlochApprox.ManyBands

/-! First eigenvalue of the continuum Bloch operator on the full form domain. -/

open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section

namespace BlochApprox.Harmonics.Ground

local instance instGroundComparisonPositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instGroundComparisonLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {M : ℝ} (B : Momentum ≃L[ℝ] Momentum) {c : ℝ} (hc : 0 < c)
  (k : Momentum) (U : BoundedCellSource M)

abbrev Domain := kineticFormDomain (reciprocalVector B)

def op := coefficientMultiplication U.value U.measurable_value U.cap

def E (c : ℝ) := spectralBlochBand (reciprocalVector B) c k U.dual 0

def cost (c : ℝ) (v : Domain B) : ℝ :=
  kineticForm (reciprocalVector B) c k v + (⟪(v : CoeffSpace), op U v⟫_ℂ).re

theorem cost_smul (c : ℝ) (a : ℂ) (v : Domain B) :
    cost B k U c (a • v) = ‖a‖ ^ 2 * cost B k U c v := by
  have h : shiftedKineticVector (reciprocalVector B) k (a • v) =
      a • shiftedKineticVector (reciprocalVector B) k v :=
    (shiftedKineticLinear (reciprocalVector B) k).map_smul a v
  unfold cost kineticForm
  rw [h, norm_smul, Submodule.coe_smul_of_tower, map_smul, inner_smul_left, inner_smul_right,
    ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem one_dim_value (c : ℝ) (T : BlochSpaces (reciprocalVector B) 0)
    (u : BlochState T) :
    sSup (range fun w : BlochState T => cost B k U c (w.val : Domain B)) =
      cost B k U c (u.val : Domain B) := by
  apply IsGreatest.csSup_eq
  refine ⟨mem_range_self u, ?_⟩
  rintro _ ⟨w,rfl⟩
  have hn : (u.val : T.1) ≠ 0 := norm_ne_zero_iff.mp (u.property.trans_ne one_ne_zero)
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one T.property hn w.val
  have hna : ‖a‖ = 1 := by
    have h := w.property
    rw [← ha, norm_smul, u.property, mul_one] at h
    exact h
  change cost B k U c (w.val : Domain B) ≤ cost B k U c (u.val : Domain B)
  rw [← ha, Submodule.coe_smul_of_tower, cost_smul, hna, one_pow, one_mul]

include hc in
private theorem E_le_unit (v : Domain B) (hv : ‖(v : CoeffSpace)‖ = 1) :
    E B k U c ≤ cost B k U c v := by
  let f := fun T : BlochSpaces (reciprocalVector B) 0 =>
    sSup (range fun w : BlochState T => cost B k U c (w.val : Domain B))
  have hE : E B k U c = sInf (range f) := by
    rw [E, spectralBlochBand_eq_full _ (reciprocal_finite_sublevels B) hc]
    unfold fullBlochBand frameBand
    apply congrArg sInf
    apply congrArg (fun g : BlochSpaces (reciprocalVector B) 0 → ℝ => range g)
    funext T
    apply congrArg sSup
    apply congrArg (fun g : BlochState T → ℝ => range g)
    funext w
    change _ = cost B k U c (w.val : Domain B)
    rw [cost, op, coefficientMultiplication_rayleigh, Complex.ofReal_re]
    rfl
  have hb : BddBelow (range f) := by
    refine ⟨-‖op U‖, ?_⟩
    rintro _ ⟨T,rfl⟩
    letI : Nontrivial T.1 := Module.nontrivial_of_finrank_pos (R := ℂ)
      (by rw [T.property]; omega)
    obtain ⟨w, hw⟩ := exists_ne (0 : T.1)
    let u : BlochState T := ⟨((‖w‖⁻¹ : ℝ) : ℂ) • w, by
      change ‖((‖w‖⁻¹ : ℝ) : ℂ) • w‖ = 1
      have hn : ‖((‖w‖⁻¹ : ℝ) : ℂ) • (w : T.1)‖ =
          ‖((‖w‖⁻¹ : ℝ) : ℂ)‖ * ‖w‖ := norm_smul _ w
      rw [hn, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]⟩
    let z : Domain B := u.val
    have hz : ‖(z : CoeffSpace)‖ = 1 := u.property
    change -‖op U‖ ≤ f T
    dsimp only [f]
    rw [one_dim_value B k U c T u]
    have h := reInner_op_le (-(op U)) (z : CoeffSpace)
    rw [ContinuousLinearMap.neg_apply, inner_neg_right, Complex.neg_re, norm_neg,
      hz, one_pow, mul_one] at h
    change -‖op U‖ ≤ cost B k U c z
    unfold cost kineticForm
    exact le_add_of_nonneg_of_le (by positivity) (neg_le.mp h)
  have hn : v ≠ 0 := by
    intro h
    rw [h, Submodule.coe_zero, norm_zero] at hv
    exact zero_ne_one hv
  let T : BlochSpaces (reciprocalVector B) 0 :=
    ⟨Submodule.span ℂ {v}, finrank_span_singleton hn⟩
  let u : BlochState T := ⟨⟨v, Submodule.mem_span_singleton_self v⟩, hv⟩
  rw [hE]
  exact (csInf_le hb (mem_range_self T)).trans_eq (one_dim_value B k U c T u)

include hc in
theorem rayleigh (v : Domain B) :
    E B k U c * ‖(v : CoeffSpace)‖^2 ≤ cost B k U c v := by
  by_cases hv : (v : CoeffSpace) = 0
  · have hz : v = 0 := Subtype.ext hv
    rw [hz, ← zero_smul ℂ (0 : Domain B), cost_smul, zero_smul]
    simp
  have hp := norm_pos_iff.mpr hv
  let a : ℂ := ((‖(v : CoeffSpace)‖⁻¹ : ℝ) : ℂ)
  have ha : ‖a‖ = ‖(v : CoeffSpace)‖⁻¹ := by
    unfold a
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hn : ‖((a • v : Domain B) : CoeffSpace)‖ = 1 := by
    rw [Submodule.coe_smul_of_tower, norm_smul, ha, inv_mul_cancel₀ hp.ne']
  have h := E_le_unit B hc k U (a • v) hn
  rw [cost_smul, ha, inv_pow, inv_mul_eq_div] at h
  exact (le_div_iff₀ (by positivity)).mp h

def mode (j : Grid) : CoeffSpace := lp.single 2 j 1

theorem mode_mem (j : Grid) : mode j ∈ Domain B := by
  change Memℓp (mulCoeffs (fun i => ‖reciprocalVector B i‖) (mode j)) 2
  have he : mulCoeffs (fun i => ‖reciprocalVector B i‖) (mode j) =
      ⇑(lp.single 2 j (‖reciprocalVector B j‖ : ℂ) : CoeffSpace) := by
    funext i
    by_cases h : i = j
    · subst i
      simp [mulCoeffs, mode, lp.single_apply_self]
    · rw [mulCoeffs, mode, lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, mul_zero]
  rw [he]
  exact lp.memℓp _

theorem mode_one (j : Grid) : ‖mode j‖ = 1 := by
  rw [mode, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]

private theorem mode_inner (j : Grid) (v : CoeffSpace) : ⟪mode j, v⟫_ℂ = v j := by
  rw [mode, lp.inner_single_left]
  simp [RCLike.inner_apply]

private theorem mode_orthogonal (m n : ℤ × ℤ) :
    (∫ x, cellCharacter (-m) x * cellCharacter n x ∂cellMeasure) = if m = n then (1 : ℂ) else 0 := by
  have h (i j : ℤ) : (∫ x, fourier (-i) x * fourier j x ∂circleMeasure) =
      if i = j then (1 : ℂ) else 0 := by
    have horth := orthonormal_iff_ite.1 (orthonormal_fourier (T := (1 : ℝ))) i j
    rw [ContinuousMap.inner_toLp] at horth
    simp_rw [← fourier_neg] at horth
    simpa only [mul_comm (fourier (-i) _)] using horth
  change (∫ x, cellCharacter (-m) x * cellCharacter n x ∂cellMeasure) = _
  simp only [cellCharacter, Prod.fst_neg, Prod.snd_neg]
  have he (x : Cell) :
      fourier (-m.1) x.1 * fourier (-m.2) x.2 * (fourier n.1 x.1 * fourier n.2 x.2) =
      (fourier (-m.1) x.1 * fourier n.1 x.1) * (fourier (-m.2) x.2 * fourier n.2 x.2) := by
    ring
  simp_rw [he]
  rw [integral_prod_mul (fun x : UnitCircle => fourier (-m.1) x * fourier n.1 x)
    (fun x : UnitCircle => fourier (-m.2) x * fourier n.2 x), h, h]
  by_cases h₁ : m.1 = n.1 <;> by_cases h₂ : m.2 = n.2 <;>
    simp [Prod.ext_iff, h₁, h₂]

private theorem synth_mode (j : Grid) :
    cellFourierTransform.symm (mode j) =ᵐ[cellMeasure] cellCharacter (j 0, j 1) := by
  let f := cellMode (j 0, j 1)
  let u := ContinuousMap.toLp 2 cellMeasure ℂ f
  have hf : u =ᵐ[cellMeasure] cellCharacter (j 0, j 1) :=
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) cellMeasure f
  have he : cellFourierTransform u = mode j := by
    apply Subtype.ext
    funext i
    change cellFourierTransform u i = mode j i
    rw [cellFourierTransform_apply]
    refine (integral_congr_ae (g := fun x => cellCharacter (-(i 0, i 1)) x *
      cellCharacter (j 0, j 1) x) ?_).trans ?_
    · filter_upwards [hf] with x hx
      rw [hx]
    rw [mode_orthogonal]
    by_cases h : i = j
    · subst i
      simp [mode]
    · have hne : (i 0,i 1) ≠ (j 0,j 1) := by
        intro e
        apply h
        simp only [Prod.mk.injEq] at e
        funext a
        fin_cases a
        · exact e.1
        · exact e.2
      rw [if_neg hne, mode, lp.single_apply_ne _ _ _ h]
  rw [← he, LinearIsometryEquiv.symm_apply_apply]
  exact hf

theorem op_mode (i j : Grid) :
    op U (mode j) i = cellCoeff U.value (i 0 - j 0, i 1 - j 1) := by
  let f := cellFourierTransform.symm (mode j)
  change cellFourierTransform (waveMultiplication U.value U.measurable_value U.cap f) i = _
  rw [cellFourierTransform_apply, cellCoeff]
  apply integral_congr_ae
  filter_upwards [waveMultiplication_ae U.value U.measurable_value U.cap f,
    synth_mode j] with x hx hy
  change f x = _ at hy
  rw [hx, hy, mul_comm (U.value x : ℂ), ← mul_assoc, ← cellCharacter_add_index]
  congr 2
  ext <;> simp <;> ring

theorem op_row (v : CoeffSpace) (j : Grid) :
    op U v j = ∑' i : Grid, cellCoeff U.value (i 0,i 1) * v (j-i) := by
  have h : ⟪op U (mode j), v⟫_ℂ = ⟪mode j, op U v⟫_ℂ :=
    coefficientMultiplication_symmetric U.value U.measurable_value U.cap _ _
  rw [← mode_inner j (op U v), ← h, lp.inner_eq_tsum, ← (Equiv.subLeft j).tsum_eq]
  apply tsum_congr
  intro i
  rw [RCLike.inner_apply, Equiv.subLeft_apply, op_mode, cellCoeff_conj, mul_comm]
  have e : -((j-i) 0 - j 0,(j-i) 1 - j 1) = (i 0,i 1) := by
    ext <;> simp only [Prod.fst_neg, Prod.snd_neg, Pi.sub_apply] <;> abel
  rw [e]

theorem smooth_coeff {β : ℝ} (hβ : 0 < β) (j : ℤ × ℤ) :
    cellCoeff (boundedGaussian B hβ U).value j =
      (gaussianWeight B β j : ℂ) * cellCoeff U.value j := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (U.cap 0)
  have h := effectiveDual_coeff (a := gaussianWeight B β) (fun _ => (Real.exp_pos _).le)
    (gaussianWeight_summable B hβ) (gaussianWeight_even B β) hM U.dual (U.dual_mem hM) j
  rw [← boundedGaussian_dual B hβ U] at h
  simpa only [BoundedCellSource.dual, dualCellCoeff_eq_cellCoeff] using h

include hc in
theorem exists_eigen :
    ∃ v : CoeffSpace, ‖v‖ = 1 ∧ ∀ j,
      ((c * ‖reciprocalVector B j + k‖^2 : ℝ) : ℂ) * v j + op U v j =
        (E B k U c : ℂ) * v j := by
  obtain ⟨s,H,R,_,_,honto,hleft,hR,_,hcount⟩ :=
    exists_bloch_operator_ordered_eq _ (reciprocal_finite_sublevels B) hc k
      U.value U.measurable_value U.cap
  have iff_count (t : ℝ) :
      fourierEigenCountLE (fun j => c * ‖reciprocalVector B j + k‖^2) (op U) 0 t ↔
        E B k U c ≤ t := by
    rw [E, spectralBlochBand_eq_full _ (reciprocal_finite_sublevels B) hc]
    exact (fourierEigenCountLE_iff _ _ s H R honto hleft hR 0 t).trans (hcount 0 t)
  obtain ⟨v,a,ho,hv⟩ := (iff_count (E B k U c)).mpr le_rfl
  have he : E B k U c = a 0 := by
    refine le_antisymm ((iff_count (a 0)).mp ⟨v,a,ho,fun i => ?_⟩) (hv 0).1
    rw [show i = 0 by omega]
    exact ⟨le_rfl,(hv 0).2⟩
  rw [he]
  exact ⟨v 0,ho.1 0,(hv 0).2⟩

private theorem reciprocal_zero : reciprocalVector B 0 = 0 := by
  have he : (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun _ => (0 : ℝ)) = 0 := by
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    rfl
  simp only [reciprocalVector, Pi.zero_apply, Int.cast_zero, he, map_zero]

include hc in
theorem E_le_mean :
    E B k U c ≤ c * ‖k‖^2 + (cellCoeff U.value 0).re := by
  let v : Domain B := ⟨mode 0, mode_mem B 0⟩
  have hn : ‖(v : CoeffSpace)‖ = 1 := mode_one _
  have hs : shiftedKineticVector (reciprocalVector B) k v =
      (‖k‖ : ℂ) • (v : CoeffSpace) := by
    apply Subtype.ext
    funext i
    change (‖reciprocalVector B i + k‖ : ℂ) * mode 0 i = (‖k‖ : ℂ) * mode 0 i
    by_cases h : i = 0
    · rw [h,reciprocal_zero,zero_add]
    · rw [mode,lp.single_apply_ne _ _ _ h,mul_zero,mul_zero]
  refine (E_le_unit B hc k U v hn).trans_eq ?_
  rw [cost, kineticForm, hs, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    hn, mul_one]
  change c * ‖k‖ ^ 2 + (⟪mode 0, op U (mode 0)⟫_ℂ).re = _
  rw [mode_inner, op_mode, sub_self, sub_self]
  rfl

section Smoothed

variable {σ : ℝ} (hσ : 0 < σ) (W : BoundedCellSource M) (q : BrillouinZone B)

include hc in
theorem band_le :
    Many.band B (c:=c) hσ W (0 : Fin 1) q ≤ c * ‖q.val‖^2 + (cellCoeff W.value 0).re := by
  have hb : 0 < σ^2/2 := by positivity
  refine (E_le_mean B hc q.val (boundedGaussian B hb W)).trans_eq ?_
  rw [smooth_coeff]
  have h0 : gaussianWeight B (σ^2/2) 0 = 1 := by
    change Real.exp (-(σ^2/2) * ‖reciprocalVector B ![0,0]‖^2) = 1
    have he : (![0,0] : Grid) = 0 := by funext i; fin_cases i <;> rfl
    simp [he, reciprocal_zero]
  rw [h0, Complex.ofReal_one, one_mul]

include hc in
theorem exists_rows :
    ∃ v : Grid → ℂ, (∃ i, v i ≠ 0) ∧ (∀ i, ‖v i‖ ≤ 1) ∧ ∀ j,
      ((c * ‖reciprocalVector B j + q.val‖^2 : ℝ) : ℂ) * v j +
        (∑' i : Grid, (gaussianWeight B (σ^2/2) (i 0,i 1) : ℂ) *
          cellCoeff W.value (i 0,i 1) * v (j-i)) =
          (Many.band B (c:=c) hσ W (0 : Fin 1) q : ℂ) * v j := by
  have hb : 0 < σ^2/2 := by positivity
  obtain ⟨v,hn,he⟩ := exists_eigen B hc q.val (boundedGaussian B hb W)
  refine ⟨v,?_,fun i => (lp.norm_apply_le_norm (p := (2 : ℝ≥0∞)) (by norm_num) v i).trans_eq hn,
    fun j => ?_⟩
  · by_contra hz
    have h0 : v = 0 := Subtype.ext (funext (fun i => not_not.mp (fun h => hz ⟨i,h⟩)))
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have h := he j
  rw [op_row] at h
  simp_rw [smooth_coeff] at h
  exact h

end Smoothed

end BlochApprox.Harmonics.Ground

#print axioms BlochApprox.Harmonics.Ground.rayleigh
#print axioms BlochApprox.Harmonics.Ground.band_le
#print axioms BlochApprox.Harmonics.Ground.exists_rows
