import BlochApprox.ND.Sharp

/-! A three-mode example. Smoothing is allowed to erase every frequency
outside {0,n,−n}. The same quadratic rate still holds. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

open UnitAddTorus Asymptotics

local instance cosine_period : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

def realWave (n : GridD d) (z : ℂ) : Signal d :=
  ⟨fun x => (z * mFourier n x).re,Complex.continuous_re.comp
    (continuous_const.mul (mFourier n).continuous)⟩

def cosine (n : GridD d) (α : ℝ) : Signal d := 1 + realWave n α

def waveSlope (n : GridD d) (z : ℂ) (i : Fin d) := z * (2 * Real.pi * Complex.I * (n i : ℂ))

theorem wave_partial (n : GridD d) (z : ℂ) (i : Fin d) :
    Partial (realWave n z) i (realWave n (waveSlope n z i)) := by
  intro x s
  have h := (hasDerivAt_fourier 1 (n i) s).const_mul (z * mFourier n x)
  have e := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h
  simp only [realWave,ContinuousMap.coe_mk,char_add,char_axis,waveSlope]
  simp only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_one,div_one] at e
  convert e using 1
  · ext t
    rw [mul_assoc z]
  · congr 1
    ring

theorem cosine_smooth (n : GridD d) (α : ℝ) : PureC2 (cosine n α) := by
  refine ⟨fun i => realWave n (waveSlope n α i),
    fun i => realWave n (waveSlope n (waveSlope n α i) i),fun i => ⟨?_,wave_partial _ _ _⟩⟩
  intro x s
  exact (wave_partial n α i x s).const_add 1

theorem cosine_apply (n : GridD d) (α : ℝ) (x : ND.Cell d) :
    cosine n α x = 1 + α * (mFourier n x).re := by
  simp [cosine,realWave]

theorem cosine_positive (n : GridD d) {α : ℝ} (ha : |α| < 1) (x : ND.Cell d) :
    0 < cosine n α x := by
  have he : ‖mFourier n x‖ = 1 := by
    simp [mFourier,norm_prod,fourier_apply]
  have h := mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm (mFourier n x)).trans_eq he)
    (abs_nonneg α)
  rw [← abs_mul,mul_one] at h
  rw [cosine_apply]
  linarith [(abs_le.mp h).1]

theorem cosine_expansion (n : GridD d) (α : ℝ) (x : ND.Cell d) :
    (cosine n α x : ℂ) = mFourier 0 x + (α:ℂ)/2 * (mFourier n x + mFourier (-n) x) := by
  rw [cosine_apply,mFourier_zero,ContinuousMap.one_apply,mFourier_neg,Complex.add_conj]
  push_cast
  ring

theorem cosine_coeff (n j : GridD d) (α : ℝ) :
    coeff (cosine n α) j =
      (if j = 0 then (1:ℂ) else 0) +
      (α:ℂ)/2 * ((if j = n then 1 else 0) + (if j = -n then 1 else 0)) := by
  have hi (l) := ((mFourier (-j)).continuous.mul (mFourier l).continuous).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  have he (x : ND.Cell d) :
      mFourier (-j) x * (cosine n α x : ℂ) =
      mFourier (-j) x * mFourier 0 x +
        (α:ℂ)/2 * (mFourier (-j) x * mFourier n x + mFourier (-j) x * mFourier (-n) x) := by
    rw [cosine_expansion]; ring
  unfold coeff
  simp_rw [he]
  rw [integral_add (g := fun x => (α:ℂ)/2 * (mFourier (-j) x * mFourier n x +
    mFourier (-j) x * mFourier (-n) x)) (hi 0) (((hi n).add (hi (-n))).const_mul _),integral_const_mul,
    integral_add (hi n) (hi (-n)),fourier_orth,fourier_orth,fourier_orth]

theorem cosine_mass {n : GridD d} (hn : n ≠ 0) (α : ℝ) :
    (∫ x, cosine n α x) = 1 := by
  have h := cosine_coeff n 0 α
  simp only [coeff,neg_zero,mFourier_zero,ContinuousMap.one_apply,one_mul,
    integral_complex_ofReal,if_pos rfl,if_neg (Ne.symm hn),if_neg (Ne.symm (neg_ne_zero.mpr hn)),
    add_zero,mul_zero] at h
  exact Complex.ofReal_injective (by simpa using h)

theorem cosine_nonconstant {n : GridD d} (hn : n ≠ 0) {α : ℝ} (ha : α ≠ 0) :
    ¬Flat (cosine n α) := by
  rintro ⟨a,he⟩
  have h := cosine_mass hn α
  have h' := cosine_apply n α 0
  rw [he] at h h'
  simp [mFourier] at h h'
  exact ha (by linarith)

theorem three_modes {V : ND.Cell d → ℝ} (hV : Admissible M V) (n : GridD d) (α : ℝ)
    {j : GridD d} (h₀ : j ≠ 0) (h₁ : j ≠ n) (h₂ : j ≠ -n) :
    coeff (field (cosine n α) V) j = 0 := by
  rw [field_coeff hV,cosine_coeff]
  simp [h₀,h₁,h₂]

/-- Even when every attainable potential has at most three nonzero Fourier
coefficients, reoptimizing the source has the same sharp worst-case cost. -/
theorem cosine_rate [NeZero d] (B : BasisD d) (hc : 0 < c) (hM : 0 < M)
    {n : GridD d} (hn : n ≠ 0) {α : ℝ} (ha : α ≠ 0) {O : Set (Mom d)}
    (hO : MeasurableSet O) (ho : O ⊆ zone B) (hp : 0 < volume O) {N : ℕ} (hN : 0 < N) :
    IsTheta atTop (worst B c (cosine n α) M O N) (fun p : ℕ => 1 / (p:ℝ)^2) := by
  obtain ⟨_,hG⟩ := (cosine_smooth n α).first
  obtain ⟨_,_,_,_,h⟩ := sharp_rate B hc hM hG (cosine_nonconstant hn ha)
    (cosine_mass hn α) hO ho hp zero_lt_one
  exact (h N hN).2.1

end BlochApprox.ND
