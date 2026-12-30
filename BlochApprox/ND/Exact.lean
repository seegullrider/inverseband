import BlochApprox.ND.Upper
import BlochApprox.ND.Average

/-! Exact fits in two limiting cases. A constant smoothing kernel only sees
the mean. For a positive averaging kernel, one scalar average of any single
ordered energy can be matched by a constant source. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

open UnitAddTorus

theorem constant_cutoff (p : ℕ) (a : ℝ) : Cutoff p (fun _ : ND.Cell d => a) := by
  intro j hj
  have hj' : j ≠ 0 := by
    rintro rfl
    exact hj (freqBox_iff.mpr (by simp))
  have he := fourier_orth j 0
  simp only [mFourier_zero,ContinuousMap.one_apply,mul_one,if_neg hj'] at he
  rw [coeff,integral_mul_const,he,zero_mul]

theorem constant_admissible {a : ℝ} (h : ‖a‖ ≤ M) :
    Admissible M (fun _ : ND.Cell d => a) := ⟨measurable_const,fun _ => h⟩

variable {V : ND.Cell d → ℝ} {G : Signal d}

theorem flat_exact (hG : Flat G) (hV : Admissible M V) :
    ∃ a : ℝ, Admissible M (fun _ : ND.Cell d => a) ∧
      (∀ p : ℕ, Cutoff p (fun _ : ND.Cell d => a)) ∧
      field G (fun _ => a) = field G V := by
  obtain ⟨r,rfl⟩ := hG
  refine ⟨∫ x, V x,constant_admissible ?_,fun p => constant_cutoff p _,?_⟩
  · apply (norm_integral_le_integral_norm V).trans
    simpa using integral_mono hV.integrable.norm (integrable_const M) hV.2
  ext x
  rw [field_constant,field_apply hV.integrable]
  simp [integral_mul_const]

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ] [NeZero d] (B : BasisD d) (k : C(K,Mom d))

def bandAverage (c : ℝ) (G : Signal d) (n : ℕ) (V : ND.Cell d → ℝ) :=
  ∫ x, band B c (k x) (field G V) n ∂μ

/-- For every probability distribution of momenta and every ordered band,
one prescribed average is insufficient to force an approximation error. -/
theorem one_average_exact (hc : 0 < c) (hk : ∀ x, k x ∈ zone B) (hM : 0 ≤ M)
    (hG : ∀ x, 0 ≤ G x) (hg : (∫ x, G x) = 1) (hV : Admissible M V) (n : ℕ) :
    ∃ a : ℝ, Admissible M (fun _ : ND.Cell d => a) ∧
      (∀ p : ℕ, Cutoff p (fun _ : ND.Cell d => a)) ∧
      bandAverage μ B k c G n (fun _ => a) = bandAverage μ B k c G n V := by
  let e := fun v : Signal d => fun x => band B c (k x) v n
  have hi (v) : Integrable (e v) μ :=
    ((band_continuousOn B hc v n).comp_continuous k.continuous hk).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let a := (∫ x, e (field G V) x ∂μ) - ∫ x, e 0 x ∂μ
  have hb : ‖field G V‖ ≤ M :=
    (ContinuousMap.norm_le _ hM).mpr (field_admissible hV hG hg).2
  have ha : ‖a‖ ≤ M := by
    unfold a
    rw [← integral_sub (hi _) (hi _)]
    apply (norm_integral_le_integral_norm _).trans
    have h (x) : ‖e (field G V) x - e 0 x‖ ≤ M := by
      rw [Real.norm_eq_abs]
      exact (band_lip B hc (k x) (field G V) 0 n).trans (by simpa using hb)
    simpa using integral_mono ((hi _).sub (hi _)).norm (integrable_const M) h
  refine ⟨a,constant_admissible ha,fun p => constant_cutoff p _,?_⟩
  have he (x) : e (field G (fun _ => a)) x = a + e 0 x := by
    unfold e
    rw [field_constant,hg,mul_one]
    simpa only [add_zero] using band_shift B hc (k x) 0 a n
  change (∫ x, e (field G (fun _ => a)) x ∂μ) = ∫ x, e (field G V) x ∂μ
  simp_rw [he]
  rw [integral_add (integrable_const a) (hi _),integral_const,measureReal_univ_eq_one,
    one_smul,sub_add_cancel]

end BlochApprox.ND
