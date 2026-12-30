import BlochApprox.ND.Convolution

/-! Compactness of the attainable potentials, with and without a source cutoff. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

open UnitAddTorus

def charges (d : ℕ) (M : ℝ) := charge '' {U : ND.Cell d → ℝ | Admissible M U}

theorem charges_compact (d : ℕ) (hM : 0 ≤ M) : IsCompact (charges d M) := by
  have he : charges d M = restrictInput '' sourceBall (Lp ℝ 1 (volume : Measure (ND.Cell d))) M := by
    ext f
    constructor
    · rintro ⟨U,hU,rfl⟩
      exact ⟨_,boundedSourceWeakDual_mem volume U hU.1 hU.2 hM,restrictInput_eq hU⟩
    · rintro ⟨V,hV,rfl⟩
      obtain ⟨U,hm,hb,rfl⟩ := weakSource_exists_bounded_representative volume hM V hV
      exact ⟨U,⟨hm,hb⟩,(restrictInput_eq (show Admissible M U from ⟨hm,hb⟩)).symm⟩
  rw [he]
  exact (sourceBall_compact _).image restrictInput_continuous

def weakCoeff (j : GridD d) (V : Functional d) : ℂ :=
  (V ⟨fun x => (mFourier (-j) x).re,Complex.continuous_re.comp (mFourier _).continuous⟩ : ℂ) +
  (V ⟨fun x => (mFourier (-j) x).im,Complex.continuous_im.comp (mFourier _).continuous⟩ : ℂ) * Complex.I

theorem weakCoeff_continuous (j : GridD d) : Continuous (weakCoeff j) :=
  (Complex.continuous_ofReal.comp (WeakDual.eval_continuous _)).add
    ((Complex.continuous_ofReal.comp (WeakDual.eval_continuous _)).mul continuous_const)

theorem weakCoeff_apply (j : GridD d) {U : ND.Cell d → ℝ} (hu : Integrable U) :
    weakCoeff j (charge U) = coeff U j := by
  let v : Signal d := ⟨fun x => (mFourier (-j) x).re,Complex.continuous_re.comp (mFourier _).continuous⟩
  let w : Signal d := ⟨fun x => (mFourier (-j) x).im,Complex.continuous_im.comp (mFourier _).continuous⟩
  change (charge U v : ℂ) + (charge U w : ℂ) * Complex.I = _
  rw [charge_apply hu,charge_apply hu,← integral_complex_ofReal,← integral_complex_ofReal,
    ← integral_mul_const,← integral_add (int_mul_signal hu v).ofReal
      ((int_mul_signal hu w).ofReal.mul_const _)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [v,w,ContinuousMap.coe_mk,Complex.ofReal_mul,mul_assoc,← mul_add,Complex.re_add_im]
  exact mul_comm _ _

theorem charges_cutoff (p : ℕ) (hM : 0 ≤ M) :
    IsCompact (charge '' {U : ND.Cell d → ℝ | Admissible M U ∧ Cutoff p U}) := by
  let S := ⋂ j ∉ freqBox d p, {V : Functional d | weakCoeff j V = 0}
  have hs : IsClosed S := isClosed_iInter (fun j => isClosed_iInter
    (fun _ => isClosed_eq (weakCoeff_continuous j) continuous_const))
  have he : charge '' {U : ND.Cell d → ℝ | Admissible M U ∧ Cutoff p U} = charges d M ∩ S := by
    ext V
    constructor
    · rintro ⟨U,⟨hu,hc⟩,rfl⟩
      exact ⟨⟨_,hu,rfl⟩,mem_iInter₂.mpr (fun j hj =>
        (weakCoeff_apply j hu.integrable).trans (hc j hj))⟩
    · rintro ⟨⟨U,hu,rfl⟩,h⟩
      refine ⟨U,⟨hu,fun j hj => ?_⟩,rfl⟩
      rw [← weakCoeff_apply j (Admissible.integrable hu)]
      exact mem_iInter₂.mp h j hj
  rw [he]
  exact (charges_compact d hM).inter_right hs

theorem field_compact (G : Signal d) (hM : 0 ≤ M) {S : Set (ND.Cell d → ℝ)}
    (hs : ∀ U ∈ S, Admissible M U) (hk : IsCompact (charge '' S)) :
    IsCompact (field G '' S) := by
  have hb : charge '' S ⊆ sourceBall (Signal d) M := by
    rintro _ ⟨U,hu,rfl⟩
    exact (hs U hu).charge_mem
  have h := hk.image_of_continuousOn ((smooth_continuous hM G).mono hb)
  rw [image_image] at h
  exact h

end BlochApprox.ND
