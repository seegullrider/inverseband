import BlochApprox.HarmonicBounds
import BlochApprox.FejerKernel
import Mathlib.Data.Int.Interval

/-! Fourier coefficients of the actual Fejér kernels and their averages. -/

open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

noncomputable section

namespace BlochApprox.Harmonics

local instance instFejerMultipliersPositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instFejerMultipliersLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private def window (p : ℕ) : Finset ℤ := Finset.Icc 0 (p : ℤ)

private theorem fourierSum_eq (p : ℕ) :
    fourierSum p = ∑ i ∈ window p, fourier i := by
  unfold fourierSum
  refine Finset.sum_bij (fun j _ => (j : ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    simp only [Finset.mem_range] at hj
    rw [window, Finset.mem_Icc]
    change (0 : ℤ) ≤ (j : ℤ) ∧ (j : ℤ) ≤ (p : ℤ)
    constructor <;> omega
  · intro i _ j _ h
    change (i : ℤ) = (j : ℤ) at h
    exact_mod_cast h
  · intro i hi
    rw [window, Finset.mem_Icc] at hi
    refine ⟨i.toNat, Finset.mem_range.2 (by omega), ?_⟩
    change ((i.toNat : ℕ) : ℤ) = i
    omega

private theorem window_overlap (p : ℕ) (n : ℤ) :
    (window p |>.filter fun j => j + n ∈ window p) =
      Finset.Icc (max 0 (-n)) (min (p : ℤ) ((p : ℤ) - n)) := by
  ext j
  simp only [window, Finset.mem_filter, Finset.mem_Icc, max_le_iff, le_min_iff]
  omega

private theorem overlap_length (p : ℕ) (n : ℤ) :
    min (p : ℤ) ((p : ℤ) - n) + 1 - max 0 (-n) = (p : ℤ) + 1 - |n| := by
  rcases le_total 0 n with hn | hn
  · rw [min_eq_right (by omega), max_eq_left (by omega), abs_of_nonneg hn]
    ring
  · rw [min_eq_left (by omega), max_eq_right (by omega), abs_of_nonpos hn]

private theorem overlap_cast (p : ℕ) (n : ℤ) :
    (((window p).filter fun j => j + n ∈ window p).card : ℝ) =
      max 0 ((p : ℝ) + 1 - |(n : ℝ)|) := by
  rw [window_overlap, Int.card_Icc, overlap_length]
  by_cases h : 0 ≤ (p : ℤ) + 1 - |n|
  · have hz := Int.toNat_of_nonneg h
    have hr : (((p : ℤ) + 1 - |n|).toNat : ℝ) = (p : ℝ) + 1 - |(n : ℝ)| := by
      exact_mod_cast hz
    rw [hr, max_eq_right]
    rw [← hr]
    positivity
  · have hz : ((p : ℤ) + 1 - |n|).toNat = 0 := Int.toNat_eq_zero.mpr (le_of_not_ge h)
    have hr : (p : ℝ) + 1 - |(n : ℝ)| ≤ 0 := by
      exact_mod_cast (le_of_not_ge h)
    rw [hz, Nat.cast_zero, max_eq_left hr]

private def boosted (p : ℕ) (n : ℤ) : C(UnitCircle, ℂ) :=
  ∑ j ∈ window p, fourier (j + n)

private theorem boosted_apply (p : ℕ) (n : ℤ) (x : UnitCircle) :
    boosted p n x = fourierSum p x * fourier n x := by
  rw [fourierSum_eq]
  simp only [boosted, ContinuousMap.sum_apply, fourier_add, Finset.sum_mul]

theorem fejerKernel1_moment (p : ℕ) (n : ℤ) :
    ∫ x, fourier (-n) x * (fejerKernel1 p x : ℂ) ∂circleMeasure =
      (tent p n : ℂ) := by
  classical
  let A := (ContinuousMap.toLp 2 circleMeasure ℂ : C(UnitCircle, ℂ) →L[ℂ] Lp ℂ 2 circleMeasure)
  have hi : ⟪A (boosted p n), A (fourierSum p)⟫_ℂ =
      (((window p).filter fun j => j + n ∈ window p).card : ℂ) := by
    have horth (i j : ℤ) : ⟪A (fourier i), A (fourier j)⟫_ℂ =
        if i = j then (1 : ℂ) else 0 :=
      orthonormal_iff_ite.1 (orthonormal_fourier (T := (1 : ℝ))) i j
    rw [fourierSum_eq, boosted, map_sum, map_sum, sum_inner]
    simp only [inner_sum, horth]
    simp [Finset.sum_filter, Finset.sum_ite_eq]
  have hq : (∫ x, fourier (-n) x * ((‖fourierSum p x‖ ^ 2 : ℝ) : ℂ) ∂circleMeasure) =
      (((window p).filter fun j => j + n ∈ window p).card : ℂ) := by
    simp only [A, ContinuousMap.inner_toLp] at hi
    rw [← hi]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change fourier (-n) x * ((‖fourierSum p x‖ ^ 2 : ℝ) : ℂ) =
        fourierSum p x * conj (boosted p n x)
      rw [boosted_apply, map_mul, ← fourier_neg, Complex.sq_norm, ← Complex.mul_conj]
      ring
  simp only [fejerKernel1, Complex.ofReal_div]
  simp_rw [← mul_div_assoc]
  rw [integral_div, hq]
  obtain hcard := congrArg Complex.ofReal (overlap_cast p n)
  push_cast at hcard
  rw [hcard]
  rw [← Complex.ofReal_div]
  apply congrArg Complex.ofReal
  unfold tent
  have hd : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have he : ((p : ℝ) + 1 - |(n : ℝ)|) / ((p : ℝ) + 1) =
      1 - |(n : ℝ)| / ((p : ℝ) + 1) := by
    rw [sub_div, div_self hd.ne']
  rw [← he]
  by_cases h : 0 ≤ (p : ℝ) + 1 - |(n : ℝ)|
  · rw [max_eq_right h, max_eq_right (div_nonneg h hd.le)]
  · rw [max_eq_left (le_of_not_ge h), zero_div,
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hd.le)]

def cellCharacter (n : ℤ × ℤ) (x : Cell) : ℂ := fourier n.1 x.1 * fourier n.2 x.2

theorem cellCharacter_add (n : ℤ × ℤ) (x y : Cell) :
    cellCharacter n (x + y) = cellCharacter n x * cellCharacter n y := by
  have h (j : ℤ) (s t : UnitCircle) : fourier j (s + t) = fourier j s * fourier j t := by
    rw [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
    rfl
  simp only [cellCharacter, Prod.fst_add, Prod.snd_add, h]
  ring

theorem cellCharacter_zero (n : ℤ × ℤ) : cellCharacter n 0 = 1 := by
  simp [cellCharacter, fourier_eval_zero]

theorem cellCharacter_norm (n : ℤ × ℤ) (x : Cell) : ‖cellCharacter n x‖ = 1 := by
  simp [cellCharacter, norm_mul, Circle.norm_coe]

theorem cellCharacter_continuous (n : ℤ × ℤ) : Continuous (cellCharacter n) :=
  ((fourier n.1).continuous.comp continuous_fst).mul ((fourier n.2).continuous.comp continuous_snd)

theorem fejerKernel2_moment (p : ℕ) (n : ℤ × ℤ) :
    ∫ x, cellCharacter (-n) x * (fejerKernel2 p x : ℂ) ∂cellMeasure =
      (fejerWeight p n : ℂ) := by
  have he : (fun x => cellCharacter (-n) x * (fejerKernel2 p x : ℂ)) =
      (fun x : Cell =>
        (fourier (-n.1) x.1 * (fejerKernel1 p x.1 : ℂ)) *
        (fourier (-n.2) x.2 * (fejerKernel1 p x.2 : ℂ))) := by
    funext x
    simp only [cellCharacter, fejerKernel2, Prod.fst_neg, Prod.snd_neg, Complex.ofReal_mul]
    ring
  rw [he, integral_prod_mul (fun x => fourier (-n.1) x * (fejerKernel1 p x : ℂ))
    (fun x => fourier (-n.2) x * (fejerKernel1 p x : ℂ)),
    fejerKernel1_moment, fejerKernel1_moment, fejerWeight,
    Complex.ofReal_mul]

theorem tent_neg (p : ℕ) (n : ℤ) : tent p (-n) = tent p n := by
  simp only [tent, Int.cast_neg, abs_neg]

theorem fejerWeight_neg (p : ℕ) (n : ℤ × ℤ) : fejerWeight p (-n) = fejerWeight p n := by
  simp only [fejerWeight, Prod.fst_neg, Prod.snd_neg, tent_neg]

def cellCoeff (U : Cell → ℝ) (n : ℤ × ℤ) : ℂ :=
  ∫ x, cellCharacter (-n) x * (U x : ℂ) ∂cellMeasure

def fejerAverage (p : ℕ) (U : Cell → ℝ) (x : Cell) : ℝ :=
  ∫ y, fejerKernel2 p y * U (x + y) ∂cellMeasure

theorem fejerAverage_measurable (p : ℕ) (U : Cell → ℝ) (hU : Measurable U) :
    Measurable (fejerAverage p U) := by
  apply StronglyMeasurable.measurable
  exact (((fejerKernel2_continuous p).measurable.comp measurable_snd).mul
    (hU.comp (measurable_fst.add measurable_snd))).stronglyMeasurable.integral_prod_right'

theorem cellCoeff_norm_le (U : Cell → ℝ) {M : ℝ} (hcap : ∀ x, ‖U x‖ ≤ M)
    (n : ℤ × ℤ) : ‖cellCoeff U n‖ ≤ M := by
  unfold cellCoeff
  have h := norm_integral_le_of_norm_le_const (C := M) (μ := cellMeasure)
    (f := fun x => cellCharacter (-n) x * (U x : ℂ)) (Eventually.of_forall fun x => by
      rw [norm_mul, cellCharacter_norm, Complex.norm_real, one_mul]
      exact hcap x)
  simpa only [measureReal_univ_eq_one, mul_one] using h

private theorem cellTranslation (y : Cell) :
    MeasurePreserving (fun x : Cell => x + y) cellMeasure cellMeasure :=
  (measurePreserving_add_right circleMeasure y.1).prod
    (measurePreserving_add_right circleMeasure y.2)

theorem cellCoeff_fejerAverage (p : ℕ) (U : Cell → ℝ) (hU : Measurable U)
    {M : ℝ} (hcap : ∀ x, ‖U x‖ ≤ M) (n : ℤ × ℤ) :
    cellCoeff (fejerAverage p U) n = (fejerWeight p n : ℂ) * cellCoeff U n := by
  obtain ⟨B, hB⟩ := (isCompact_range (fejerKernel2_continuous p)).isBounded.exists_norm_le
  have hk (y : Cell) : ‖fejerKernel2 p y‖ ≤ B := hB _ (mem_range_self y)
  let f : Cell × Cell → ℂ := fun z =>
    cellCharacter (-n) z.1 * ((fejerKernel2 p z.2 * U (z.1 + z.2) : ℝ) : ℂ)
  have hmeas : Measurable f := by
    unfold f
    exact ((cellCharacter_continuous _).measurable.comp measurable_fst).mul
      (Complex.continuous_ofReal.measurable.comp
        (((fejerKernel2_continuous _).measurable.comp measurable_snd).mul
          (hU.comp (measurable_fst.add measurable_snd))))
  have hM : 0 ≤ M := (norm_nonneg (U 0)).trans (hcap 0)
  have hB0 : 0 ≤ B := (norm_nonneg (fejerKernel2 p 0)).trans (hk 0)
  have hint : Integrable f (cellMeasure.prod cellMeasure) := by
    apply (integrable_const (B * M)).mono' hmeas.aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      simp only [f, norm_mul, cellCharacter_norm, Complex.norm_real, one_mul]
      exact mul_le_mul (hk _) (hcap _) (norm_nonneg _) hB0
  have hshift (y : Cell) :
      (∫ x, f (x, y) ∂cellMeasure) =
        (fejerKernel2 p y : ℂ) * cellCharacter n y * cellCoeff U n := by
    have htr := (cellTranslation y).integral_comp
      (MeasurableEquiv.addRight y).measurableEmbedding
      (fun x => cellCharacter (-n) x * (U x : ℂ))
    unfold cellCoeff
    rw [← htr]
    simp only [← integral_const_mul, f, Complex.ofReal_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      have hcancel : cellCharacter n y * cellCharacter (-n) (x + y) =
          cellCharacter (-n) x := by
        have hy : cellCharacter n y * cellCharacter (-n) y = 1 := by
          simp only [cellCharacter, Prod.fst_neg, Prod.snd_neg]
          calc
            _ = (fourier n.1 y.1 * fourier (-n.1) y.1) *
                (fourier n.2 y.2 * fourier (-n.2) y.2) := by ring
            _ = 1 := by rw [← fourier_add, ← fourier_add, add_neg_cancel,
              add_neg_cancel, fourier_zero, fourier_zero, one_mul]
        rw [cellCharacter_add]
        calc
          _ = cellCharacter (-n) x * (cellCharacter n y * cellCharacter (-n) y) := by ring
          _ = _ := by rw [hy, mul_one]
      calc
        _ = (fejerKernel2 p y : ℂ) * cellCharacter (-n) x * U (x + y) := by ring
        _ = (fejerKernel2 p y : ℂ) * (cellCharacter n y * cellCharacter (-n) (x + y)) *
            U (x + y) := by rw [hcancel]
        _ = _ := by ring
  calc
    cellCoeff (fejerAverage p U) n = ∫ x, (∫ y, f (x, y) ∂cellMeasure) ∂cellMeasure := by
      unfold cellCoeff fejerAverage
      simp only [← integral_complex_ofReal, ← integral_const_mul, f]
    _ = ∫ y, (∫ x, f (x, y) ∂cellMeasure) ∂cellMeasure := by
      rw [← integral_prod f hint, integral_prod_symm f hint]
    _ = (fejerWeight p n : ℂ) * cellCoeff U n := by
      simp_rw [hshift]
      rw [integral_mul_const, ← fejerWeight_neg p n, ← fejerKernel2_moment]
      simp only [neg_neg, mul_comm (cellCharacter n _)]

end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.fejerKernel2_moment
#print axioms BlochApprox.Harmonics.cellCoeff_fejerAverage
