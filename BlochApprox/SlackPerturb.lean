import BlochApprox.SlackField
import BlochApprox.SlackShift
import BlochApprox.CutoffBernstein

/-! A symmetric perturbation of a trigonometric polynomial with a detectable nonconstant
Fourier mode. Its smoothed size is proportional to the mass times the shift. -/
open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section
namespace BlochApprox.Harmonics.Response

local instance instSlackPerturbPositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instSlackPerturbLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

open Bernstein

variable {M : ℝ} (B : Momentum ≃L[ℝ] Momentum) (σ d : ℝ)

def shiftField (h : C(Cell, ℝ)) : Seq := fun i =>
  (weight B σ i : ℂ) * cellCoeff h (i 0,i 1) / (d:ℂ)

theorem shift_sources (U : BoundedCellSource M) (V h : C(Cell, ℝ))
    (he : U.value =ᵐ[cellMeasure] V) (hb : ∀ x, ‖h x‖ ≤ M - ‖V x‖) :
    ∃ W Z : BoundedCellSource M, field B σ d W = field B σ d U + shiftField B σ d h ∧
      field B σ d Z = field B σ d U - shiftField B σ d h := by
  let W : BoundedCellSource M := ⟨fun x => V x - h x, (V.continuous.sub h.continuous).measurable,
    fun x => (norm_sub_le _ _).trans (by linarith [hb x])⟩
  let Z : BoundedCellSource M := ⟨fun x => V x + h x, (V.continuous.add h.continuous).measurable,
    fun x => (norm_add_le _ _).trans (by linarith [hb x])⟩
  have hc (j : ℤ × ℤ) : cellCoeff U.value j = cellCoeff V j := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  have ha (j : ℤ × ℤ) : cellCoeff Z.value j = cellCoeff V j + cellCoeff h j := by
    have hs := Slack.coeff_sub (V+h) h j
    rw [← sub_eq_iff_eq_add]
    simp only [ContinuousMap.add_apply, add_sub_cancel_right] at hs
    exact hs.symm
  refine ⟨W,Z,?_,?_⟩
  · funext i
    rw [field_eq, Pi.add_apply, field_eq, hc]
    change ((_ - _ * cellCoeff (fun x => V x - h x) (i 0,i 1)) / _ : ℂ) = _
    rw [Slack.coeff_sub]
    unfold shiftField weight
    ring
  · funext i
    rw [field_eq, Pi.sub_apply, field_eq, hc, ha]
    unfold shiftField weight
    ring

theorem axis_nonzero (n : Grid) (hn : n ≠ 0) :
    ∃ i : Bool, 1 ≤ |(freq i (n 0,n 1) : ℝ)| := by
  have aux (j : ℤ) (h : j ≠ 0) : 1 ≤ |(j:ℝ)| := by
    have : 1 ≤ |j| := by
      have hpos : 0 < |j| := abs_pos.mpr h
      omega
    exact_mod_cast this
  by_cases h : n 0 = 0
  · refine ⟨true, aux (n 1) ?_⟩
    intro h'
    exact hn (by funext i; fin_cases i <;> simp [h,h'])
  · exact ⟨false,aux _ h⟩

def weightShift (i : Grid) : ℝ := 2 * Real.pi * (weight B σ i * indexSize (i 0,i 1))

theorem weightShift_sum {σ : ℝ} (hσ : 0 < σ) : Summable (weightShift B σ) :=
  (indexEquiv.summable_iff.mpr
    (gaussianWeight_first_moment B (by positivity : 0 < σ^2/2))).mul_left (2 * Real.pi)

theorem shift_norm {d : ℝ} (hd : 0 < d) (h : C(Cell, ℝ)) (j : Grid) :
    ‖shiftField B σ d h j‖ = weight B σ j * ‖cellCoeff h (j 0,j 1)‖ / d := by
  rw [shiftField, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hd.le, Real.norm_of_nonneg (show 0 ≤ weight B σ j from
      (Real.exp_pos _).le)]

theorem size_shift {σ d : ℝ} (hσ : 0 < σ) (hd : 0 < d)
    (h : C(Cell, ℝ)) (i : Bool) {s m : ℝ} (hs : 0 < s) (hm : 0 ≤ m)
    (hb : ∀ j, ‖cellCoeff h j‖ ≤ 2 * Real.pi * |s| * |(freq i j : ℝ)| * m) :
    Size (shiftField B σ d h) ((∑' j, weightShift B σ j) * ((m / d) * s)) := by
  refine size_of_majorant (weightShift_sum B hσ) fun j => ?_
  have hi : |(freq i (j 0,j 1) : ℝ)| ≤ indexSize (j 0,j 1) := by
    cases i <;> simp [indexSize, freq]
  have hk := (hb (j 0,j 1)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2 * Real.pi * |s|)) hm)
  rw [abs_of_pos hs] at hk
  rw [shift_norm B σ hd]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk
    (by exact (Real.exp_pos _).le : 0 ≤ weight B σ j)) hd.le).trans_eq ?_
  unfold weightShift
  ring

private theorem gain_estimate {w x y z s ε d α : ℝ}
    (hw : 0 < w) (hx : 0 ≤ x) (hz : 1 ≤ z) (hs : 0 < s)
    (hd : 0 < d) (hε : ε ≤ α*d/(4*w)) (h : α ≤ w*x/d)
    (hy : 4*s*z*(x - 2*ε) ≤ y) : α*s ≤ w*y/d := by
  have h₁ := (le_div_iff₀ hd).mp h
  have h₂ := (le_div_iff₀ (by positivity : 0 < 4*w)).mp hε
  have h₃ : 4*ε ≤ x := by
    apply le_of_mul_le_mul_left _ hw
    linarith
  have h₄ : s*x ≤ y := by
    calc
      _ ≤ 4*s*(x - 2*ε) := by nlinarith [mul_le_mul_of_nonneg_left h₃ hs.le]
      _ ≤ 4*s*z*(x - 2*ε) := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
        (by positivity) hz) (by linarith)
      _ ≤ _ := hy
  apply (le_div_iff₀ hd).mpr
  nlinarith [mul_le_mul_of_nonneg_right h₁ hs.le, mul_le_mul_of_nonneg_left h₄ hw.le]

theorem shift_step {M ε z : ℝ} (hM : 0 < M) (he : 0 < ε) (hz : 1 ≤ z) :
    ∃ l : ℝ, 0 < l ∧ ∀ p : ℕ,
      4 * Real.pi * M * ((p:ℝ)+1) * |l / ((p:ℝ)+1)| ≤ ε/2 ∧
      |l / ((p:ℝ)+1)| * z ≤ 1/2 := by
  have hz' : 0 < z := by linarith
  let l := min (ε/2/(4 * Real.pi * M)) ((1/2) / z)
  have hl : 0 < l := by unfold l; positivity
  refine ⟨l,hl,fun p => ?_⟩
  rw [abs_of_pos (by positivity : 0 < l / ((p:ℝ)+1))]
  constructor
  · rw [mul_assoc (4 * Real.pi * M),mul_div_cancel₀ _ (by positivity)]
    exact (le_div_iff₀' (by positivity : 0 < 4 * Real.pi * M)).mp (min_le_left _ _)
  · apply (le_div_iff₀ hz').mp
    exact (div_le_self hl.le (by simp)).trans (min_le_right _ _)

theorem perturb_mode {σ d : ℝ} (hσ : 0 < σ) (hd : 0 < d) (hM : 0 < M)
    (n : Grid) (hn : n ≠ 0) (α : ℝ) (ha : 0 < α) :
    ∃ l : ℝ, 0 < l ∧ ∀ (p : ℕ) (U : BoundedCellSource M), U ∈ boundedCutoff p →
        α ≤ ‖field B σ d U n‖ →
      ∃ (V W : BoundedCellSource M) (H : Seq),
        field B σ d V = field B σ d U + H ∧ field B σ d W = field B σ d U - H ∧
        H 0 = 0 ∧ Size H ((∑' i, weightShift B σ i) * ((mass U/d) * (l/((p:ℝ)+1)))) ∧
        α*(l/((p:ℝ)+1)) ≤ ‖H n‖ := by
  obtain ⟨i,hi⟩ := axis_nonzero n hn
  let w := weight B σ n
  have hw : 0 < w := Real.exp_pos _
  let ε := min M (α*d/(4*w))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨l,hl,hstep⟩ := shift_step hM he hi
  refine ⟨l,hl,fun p U hu haU => ?_⟩
  let s := l / ((p:ℝ)+1)
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨X,hX,hb,hLip⟩ := representative U hu
  obtain ⟨h,hslack,h0,hupper,hlower⟩ := Slack.perturb X hb i he (min_le_left _ _)
    (fun x => (hLip x i s).trans (hstep p).1)
  obtain ⟨V,W,hV,hW⟩ := shift_sources B σ d U X h hX hslack
  refine ⟨V,W,shiftField B σ d h,hV,hW,?_,?_,?_⟩
  · change (weight B σ 0 : ℂ) * cellCoeff h 0 / _ = _
    rw [h0,mul_zero,zero_div]
  · have hm : mass U = ∫ x, M - X x ∂cellMeasure := by
      apply integral_congr_ae
      filter_upwards [hX] with x hx
      rw [hx]
    rw [← hm] at hupper
    exact size_shift B hσ hd h i hs (mass_nonneg U) hupper
  · have hcoeff : cellCoeff (fun x => M - U.value x) (n 0,n 1) =
        cellCoeff (fun x => M - X x) (n 0,n 1) := by
      apply integral_congr_ae
      filter_upwards [hX] with x hx
      rw [hx]
    rw [field_norm B σ hd,hcoeff] at haU
    have hlow := hlower (n 0,n 1) (hstep p).2
    rw [abs_of_pos hs] at hlow
    rw [shift_norm B σ hd]
    exact gain_estimate hw (norm_nonneg _) hi hs hd (min_le_right _ _) haU hlow

/-- A single Gaussian constant controls both the deficit and the symmetric
variation, uniformly in the spectral scaling parameter d. -/
theorem size_perturb {σ : ℝ} (hσ : 0 < σ) (hM : 0 < M) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ d : ℝ, 0 < d →
      (∀ U : BoundedCellSource M, Size (field B σ d U) (G*(mass U/d))) ∧
      (∀ n : Grid, n ≠ 0 → ∀ α : ℝ, 0 < α →
       ∃ l : ℝ, 0 < l ∧ ∀ (p : ℕ) (U : BoundedCellSource M), U ∈ boundedCutoff p →
         α ≤ ‖field B σ d U n‖ →
         ∃ (V W : BoundedCellSource M) (H : Seq),
           field B σ d V = field B σ d U + H ∧ field B σ d W = field B σ d U - H ∧
           H 0 = 0 ∧ Size H (G*(mass U/d)*(l/((p:ℝ)+1))) ∧
           α*(l/((p:ℝ)+1)) ≤ ‖H n‖) := by
  let G := max 1 (max (∑' i, weight B σ i) (∑' i, weightShift B σ i))
  have h₁ : (∑' i, weight B σ i) ≤ G := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : (∑' i, weightShift B σ i) ≤ G := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨G,le_max_left _ _,fun d hd => ⟨fun U => (size_field B hσ hd U).mono
    (mul_le_mul_of_nonneg_right h₁ (div_nonneg (mass_nonneg U) hd.le)),?_⟩⟩
  intro n hn α ha
  obtain ⟨l,hl,h⟩ := perturb_mode B hσ hd hM n hn α ha
  refine ⟨l,hl,fun p U hu hm => ?_⟩
  obtain ⟨V,W,H,hV,hW,h0,hsize,hgain⟩ := h p U hu hm
  refine ⟨V,W,H,hV,hW,h0,hsize.mono ?_,hgain⟩
  rw [mul_assoc G]
  exact mul_le_mul_of_nonneg_right h₂
    (mul_nonneg (div_nonneg (mass_nonneg U) hd.le) (by positivity))

end BlochApprox.Harmonics.Response

#print axioms BlochApprox.Harmonics.Response.perturb_mode
#print axioms BlochApprox.Harmonics.Response.size_perturb
