import BlochApprox.BlochKinetic
import BlochApprox.TorusSources

/-! Concrete infinite plane-wave trial spaces and the full variational band. -/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace BlochApprox.Harmonics

local instance instBlochVariationalLpOne : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
local instance instBlochVariationalLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {dim : ℕ}
variable {P : Type*} [NormedAddCommGroup P]

/-- All n-dimensional complex subspaces of the full form domain. -/
abbrev BlochSpaces (G : GridD dim → P) (n : ℕ) :=
  {T : Submodule ℂ (kineticFormDomain G) // Module.finrank ℂ T = n + 1}

abbrev BlochState {G : GridD dim → P} {n : ℕ} (T : BlochSpaces G n) :=
  {u : T.1 // ‖u‖ = 1}

def stateVector {G : GridD dim → P} {n : ℕ} {T : BlochSpaces G n}
    (u : BlochState T) : kineticFormDomain G := (u : T.1)

private theorem stateVector_norm {G : GridD dim → P} {n : ℕ} {T : BlochSpaces G n}
    (u : BlochState T) : ‖(stateVector u : Modes dim)‖ = 1 := u.property

private theorem state_nonempty {G : GridD dim → P} {n : ℕ} (T : BlochSpaces G n) :
    Nonempty (BlochState T) := by
  letI : Nontrivial T.1 := Module.nontrivial_of_finrank_pos (R := ℂ)
    (by rw [T.property]; omega)
  obtain ⟨u, hu⟩ := exists_ne (0 : T.1)
  refine ⟨⟨((‖u‖⁻¹ : ℝ) : ℂ) • u, ?_⟩⟩
  have he : ‖((‖u‖⁻¹ : ℝ) : ℂ) • (u : T.1)‖ =
      ‖((‖u‖⁻¹ : ℝ) : ℂ)‖ * ‖u‖ := norm_smul _ u
  rw [he, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]

private def referenceMode [NeZero dim] (j : ℕ) : GridD dim := fun i => if i = 0 then (j : ℤ) else 0

private theorem referenceMode_injective [NeZero dim] : Function.Injective (referenceMode (dim := dim)) := by
  intro i j hij
  have h := congrFun hij (0 : Fin dim)
  simpa [referenceMode] using h

def singleFormVector (G : GridD dim → P) (m : GridD dim) : kineticFormDomain G :=
  ⟨lp.single 2 m 1, by
    change Memℓp (mulCoeffs (fun j => ‖G j‖) (lp.single 2 m 1)) 2
    have he : mulCoeffs (fun j => ‖G j‖) (lp.single 2 m 1) =
        ⇑(lp.single 2 m (‖G m‖ : ℂ) : Modes dim) := by
      funext j
      by_cases h : j = m
      · subst j
        simp [mulCoeffs, lp.single_apply_self]
      · rw [mulCoeffs, lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, mul_zero]
    rw [he]
    exact lp.memℓp _⟩

private theorem reference_independent [NeZero dim] (G : GridD dim → P) (n : ℕ) :
    LinearIndependent ℂ (fun j : Fin (n + 1) => singleFormVector G (referenceMode j)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let eval : kineticFormDomain G →ₗ[ℂ] ℂ :=
    { toFun := fun v => (v : Modes dim) (referenceMode j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he := congrArg eval hc
  have hi : Function.Injective (fun i : Fin (n + 1) => referenceMode (dim := dim) i) :=
    referenceMode_injective.comp Fin.val_injective
  have hs (i : Fin (n + 1)) :
      (lp.single 2 (referenceMode i) (1 : ℂ) : Modes dim) (referenceMode j) =
        if i = j then (1 : ℂ) else 0 := by
    by_cases h : i = j
    · subst i
      simp
    · rw [if_neg h, lp.single_apply_ne _ _ _ (fun heq => h (hi heq.symm))]
  rw [map_sum, map_zero] at he
  simp only [map_smul, smul_eq_mul] at he
  change (∑ i, c i * (lp.single 2 (referenceMode i) (1 : ℂ) : Modes dim)
    (referenceMode j)) = 0 at he
  simp only [hs, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at he
  exact he

private def referenceSpace [NeZero dim] (G : GridD dim → P) (n : ℕ) : BlochSpaces G n :=
  ⟨Submodule.span ℂ (range fun j : Fin (n + 1) => singleFormVector G (referenceMode j)), by
    rw [finrank_span_eq_card (reference_independent G n), Fintype.card_fin]⟩

private def zeroMomentumLinear (G : GridD dim → P) : kineticFormDomain G →ₗ[ℂ] Modes dim where
  toFun := zeroMomentumVector G
  map_add' := fun u v => by
    ext m
    change (‖G m‖ : ℂ) * ((u : Modes dim) m + (v : Modes dim) m) =
      (‖G m‖ : ℂ) * (u : Modes dim) m + (‖G m‖ : ℂ) * (v : Modes dim) m
    ring
  map_smul' := fun c v => by
    ext m
    change (‖G m‖ : ℂ) * (c * (v : Modes dim) m) =
      c * ((‖G m‖ : ℂ) * (v : Modes dim) m)
    ring

private def spaceMomentumMap (G : GridD dim → P) {n : ℕ} (T : BlochSpaces G n) :
    T.1 →L[ℂ] Modes dim := by
  haveI := FiniteDimensional.of_finrank_pos (by rw [T.property]; exact Nat.succ_pos _)
  let f := (zeroMomentumLinear G).comp T.1.subtype
  exact ⟨f, f.continuous_of_finiteDimensional⟩

private theorem state_kinetic_bound (G : GridD dim → P) {n : ℕ} {T : BlochSpaces G n}
    (u : BlochState T) :
    ‖zeroMomentumVector G (stateVector u)‖ ≤ ‖spaceMomentumMap G T‖ := by
  have h := (spaceMomentumMap G T).le_opNorm (u : T.1)
  rw [u.property, mul_one] at h
  exact h

private def referenceBound [NeZero dim] (G : GridD dim → P) (N : ℕ) : ℝ :=
  ∑ i : Fin N, ‖spaceMomentumMap G (referenceSpace G i)‖

private theorem referenceBound_nonneg [NeZero dim] (G : GridD dim → P) (N : ℕ) : 0 ≤ referenceBound G N :=
  Finset.sum_nonneg fun i _ => (spaceMomentumMap G (referenceSpace G (i : Fin N))).opNorm_nonneg

private theorem reference_state_bound [NeZero dim] (G : GridD dim → P) (N : ℕ) (i : Fin N)
    (u : BlochState (referenceSpace G i)) :
    ‖zeroMomentumVector G (stateVector u)‖ ≤ referenceBound G N :=
  (state_kinetic_bound G u).trans (Finset.single_le_sum
    (fun j _ => (spaceMomentumMap G (referenceSpace G (j : Fin N))).opNorm_nonneg)
    (Finset.mem_univ i))

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)
  (synth : Modes dim →ₗᵢ[ℝ] Lp ℂ 2 ν)

/-- The full Courant–Fischer expression with the actual wavefunction density.
The trial spaces range over the infinite form domain. -/
def frameBand (G : GridD dim → P) (c : ℝ) (k : P) (V : WeakDual ℝ (Lp ℝ 1 ν)) (i : ℕ) : ℝ :=
  sInf (range fun T : BlochSpaces G i =>
    sSup (range fun u : BlochState T => kineticForm G c k (stateVector u) +
      V (waveDensity ν (synth (stateVector u : Modes dim)))))

section BoundedZone

variable {K : Type*} [PseudoMetricSpace K]

variable (G : GridD dim → P) {c R M : ℝ} (hc : 0 < c) (hR : 0 ≤ R) (hM : 0 ≤ M)
  (k : K → P) (hk : ∀ q, ‖k q‖ ≤ R) (hmomentum : ∀ q q', ‖k q - k q'‖ ≤ dist q q')
  (N : ℕ)

private def cutoff [NeZero dim] (G : GridD dim → P) (N : ℕ) (R M c : ℝ) : ℝ :=
  referenceBound G N + 2 * R + Real.sqrt (2 * M / c)

include hR in
private theorem reference_le_cutoff [NeZero dim] :
    referenceBound G N ≤ cutoff G N R M c := by
  unfold cutoff
  linarith [Real.sqrt_nonneg (2 * M / c)]

include hR in
private theorem cutoff_nonneg [NeZero dim] : 0 ≤ cutoff G N R M c :=
  (referenceBound_nonneg G N).trans (reference_le_cutoff G (c := c) (M := M) hR N)

private def Retained [NeZero dim] (G : GridD dim → P) (i : ℕ) (B : ℝ) (T : BlochSpaces G i) : Prop :=
  ∀ u : BlochState T, ‖zeroMomentumVector G (stateVector u)‖ ≤ B

omit [PseudoMetricSpace K] in
include hk in
private theorem bounded_shift (q : K) {i : ℕ} {T : BlochSpaces G i} (u : BlochState T) {B : ℝ}
    (hB : ‖zeroMomentumVector G (stateVector u)‖ ≤ B) :
    ‖shiftedKineticVector G (k q) (stateVector u)‖ ≤ B + R := by
  have h := shiftedKineticVector_norm_le G (k q) (stateVector u)
  rw [stateVector_norm u, mul_one] at h
  exact h.trans (add_le_add hB (hk q))

include hc hk hmomentum in
private theorem kinetic_diff_bound (B : ℝ) {i : ℕ} {T : BlochSpaces G i}
    (u : BlochState T) (hu : ‖zeroMomentumVector G (stateVector u)‖ ≤ B)
    (q q' : K) :
    |kineticForm G c (k q) (stateVector u) - kineticForm G c (k q') (stateVector u)| ≤
      (2 * c * (B + R)) * dist q q' := by
  let x := ‖shiftedKineticVector G (k q) (stateVector u)‖
  let y := ‖shiftedKineticVector G (k q') (stateVector u)‖
  have hdiff : |x - y| ≤ dist q q' := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have h := shiftedKineticVector_diff_le G (k q) (k q') (stateVector u)
    rw [stateVector_norm u, mul_one] at h
    exact h.trans (hmomentum q q')
  have hsum : x + y ≤ 2 * (B + R) := by
    have hx := bounded_shift G k hk q u hu
    have hy := bounded_shift G k hk q' u hu
    dsimp [x, y]
    linarith
  change |c * x ^ 2 - c * y ^ 2| ≤ _
  rw [show c * x ^ 2 - c * y ^ 2 = c * (x-y) * (x+y) by ring]
  simp only [abs_mul]
  rw [abs_of_pos hc, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hb := mul_le_mul hdiff hsum (add_nonneg (norm_nonneg _) (norm_nonneg _)) dist_nonneg
  nlinarith only [mul_le_mul_of_nonneg_left hb hc.le]

/-- All ingredients of the Fourier trial-data record are instantiated. -/
def frameTrialData [NeZero dim] (hfinite : ∀ A : ℝ, {m : GridD dim | ‖G m‖ ^ 2 ≤ A}.Finite) :
    FourierTrialData K X (GridD dim) ν N where
  synthesize := synth
  filter := ContinuousLinearMap.id ℝ (Lp ℝ 1 ν)
  filter_norm_le := fun _ => le_rfl
  weights := fun m => ‖G m‖ ^ 2
  weights_nonneg := fun _ => sq_nonneg _
  weights_finite := hfinite
  coefficientBound := cutoff G N R M c ^ 2
  coefficientBound_nonneg := sq_nonneg _
  Family := fun i => {T : BlochSpaces G i // Retained G i (cutoff G N R M c) T}
  State := fun _ T => BlochState T.1
  family_nonempty := fun i => ⟨⟨referenceSpace G i, fun u =>
    (reference_state_bound G N i u).trans (reference_le_cutoff G (c := c) (M := M) hR N)⟩⟩
  state_nonempty := fun _ T => state_nonempty T.1
  coeff := fun _ _ u => (stateVector u : Modes dim)
  coeff_mem := fun i T u => by
    apply kineticForm_mem_energyBall G (stateVector u) (stateVector_norm u).le
    rw [kineticForm, one_mul, shiftedKineticVector_zero]
    exact (sq_le_sq₀ (norm_nonneg _) (cutoff_nonneg G hR N)).2 (T.property u)
  kinetic := fun _ _ u q => kineticForm G c (k q) (stateVector u)
  kineticBound := c * (cutoff G N R M c + R) ^ 2
  kinetic_bdd := fun _ T u q => by
    rw [kineticForm, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ hc.le
    exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg (cutoff_nonneg G hR N) hR)).2
      (bounded_shift G k hk q u (T.property u))
  momentumLip := ⟨2 * c * (cutoff G N R M c + R),
    by have := cutoff_nonneg G (c := c) (M := M) hR N; positivity⟩
  kinetic_diff_le := fun _ T u q q' =>
    kinetic_diff_bound G hc k hk hmomentum _ u (T.property u) q q'

private theorem pairing_abs_le (V : WeakDual ℝ (Lp ℝ 1 ν)) (hV : V ∈ sourceBall (Lp ℝ 1 ν) M)
    {i : ℕ} {T : BlochSpaces G i} (u : BlochState T) :
    |V (waveDensity ν (synth (stateVector u : Modes dim)))| ≤ M := by
  let f := synth (stateVector u : Modes dim)
  have hnorm : ‖waveDensity ν f‖ ≤ 1 := by
    have hn : ‖f‖ = 1 := (synth.norm_map _).trans (stateVector_norm u)
    exact (waveDensity_norm_le ν f).trans (by rw [hn, one_pow])
  rw [← Real.norm_eq_abs]
  exact ((WeakDual.toNormedDual V).le_opNorm (waveDensity ν f)).trans
    ((mul_le_mul_of_nonneg_right (mem_sourceBall.1 hV) (norm_nonneg _)).trans
      (mul_le_of_le_one_right ((norm_nonneg _).trans (mem_sourceBall.1 hV)) hnorm))

include hM in
/-- The uniform kinetic restriction is an exact equality of variational
values. The unrestricted side uses every n-dimensional subspace. -/
theorem frameBand_eq [NeZero dim] (hfinite : ∀ A : ℝ, {m : GridD dim | ‖G m‖ ^ 2 ≤ A}.Finite)
    (V : WeakDual ℝ (Lp ℝ 1 ν)) (hV : V ∈ sourceBall (Lp ℝ 1 ν) M) (i : Fin N) (q : K) :
    (frameTrialData ν synth G (M := M) hc hR k hk hmomentum N hfinite).toTrialData.band V i q =
      frameBand ν synth G c (k q) V i := by
  let B := cutoff G N R M c
  let A := c * (referenceBound G N + R) ^ 2
  let Q := fun (T : BlochSpaces G i) (u : BlochState T) =>
    kineticForm G c (k q) (stateVector u)
  let P := fun (T : BlochSpaces G i) (u : BlochState T) =>
    V (waveDensity ν (synth (stateVector u : Modes dim)))
  change (sInf (range fun T : {T : BlochSpaces G i // Retained G i B T} =>
    sSup (range fun u : BlochState T.1 => Q T.1 u + P T.1 u))) =
      sInf (range fun T : BlochSpaces G i =>
        sSup (range fun u : BlochState T => Q T u + P T u))
  apply minmax_restrict_kinetic (A := A) (M := M) (Retained G i B) Q P
  · exact state_nonempty
  · intro T u
    exact mul_nonneg hc.le (sq_nonneg _)
  · intro T u
    exact pairing_abs_le ν synth G V hV u
  · intro T
    refine ⟨c * (‖spaceMomentumMap G T‖ + R) ^ 2 + M, ?_⟩
    rintro _ ⟨u, rfl⟩
    have hu := bounded_shift G k hk q u (state_kinetic_bound G u)
    have h₁ := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (spaceMomentumMap G T).opNorm_nonneg hR)).2 hu
    have h₂ := (abs_le.1 (pairing_abs_le ν synth G V hV u)).2
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ hc.le) h₂
  · refine ⟨referenceSpace G i, fun u =>
      (reference_state_bound G N i u).trans (reference_le_cutoff G (c := c) (M := M) hR N), ?_⟩
    intro u
    have hu := bounded_shift G k hk q u (reference_state_bound G N i u)
    exact mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (add_nonneg (referenceBound_nonneg G N) hR)).2 hu) hc.le
  · intro T hT
    classical
    unfold Retained at hT
    push_neg at hT
    obtain ⟨u, hu⟩ := hT
    refine ⟨u, ?_⟩
    have hshift := zeroMomentumVector_norm_le G (k q) (stateVector u)
    rw [stateVector_norm u, mul_one] at hshift
    have h₁ : referenceBound G N + R + Real.sqrt (2 * M / c) ≤
        ‖shiftedKineticVector G (k q) (stateVector u)‖ := by
      change cutoff G N R M c < ‖zeroMomentumVector G (stateVector u)‖ at hu
      unfold cutoff at hu
      linarith [hk q]
    have hc₀ := add_nonneg (referenceBound_nonneg G N) hR
    have hs := Real.sqrt_nonneg (2 * M / c)
    have h₂ := (sq_le_sq₀ (add_nonneg hc₀ hs) (norm_nonneg _)).2 h₁
    have h₃ := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hc₀) hs
    have h₄ := mul_le_mul_of_nonneg_left h₂ hc.le
    have h₅ : c * (Real.sqrt (2 * M / c)) ^ 2 = 2 * M := by
      rw [Real.sq_sqrt (div_nonneg (by positivity) hc.le), mul_div_cancel₀ _ hc.ne']
    have h₆ : 0 ≤ c * (2 * (referenceBound G N + R) * Real.sqrt (2 * M / c)) :=
      mul_nonneg hc.le h₃
    change A + 2 * M ≤ c * ‖shiftedKineticVector G (k q) (stateVector u)‖ ^ 2
    dsimp [A]
    nlinarith only [h₄, h₅, h₆]

end BoundedZone

/-- The original planar realization. -/
abbrev fullBlochBand (G : Grid → P) := frameBand cellMeasure cellSynthesis G

section
variable {K : Type*} [PseudoMetricSpace K]
variable (G : Grid → P) {c R M : ℝ} (hc : 0 < c) (hR : 0 ≤ R) (hM : 0 ≤ M)
  (k : K → P) (hk : ∀ q, ‖k q‖ ≤ R) (hmomentum : ∀ q q', ‖k q - k q'‖ ≤ dist q q')
  (N : ℕ)

abbrev concreteBlochTrialData (hfinite : ∀ A : ℝ, {m : Grid | ‖G m‖ ^ 2 ≤ A}.Finite) :=
  frameTrialData cellMeasure cellSynthesis G (M := M) hc hR k hk hmomentum N hfinite

include hM in
theorem concreteBlochBand_eq_full (hfinite : ∀ A : ℝ, {m : Grid | ‖G m‖ ^ 2 ≤ A}.Finite)
    (V : CellSource) (hV : V ∈ sourceBall CellDensity M) (i : Fin N) (q : K) :
    (concreteBlochTrialData G (M := M) hc hR k hk hmomentum N hfinite).toTrialData.band V i q =
      fullBlochBand G c (k q) V i :=
  frameBand_eq cellMeasure cellSynthesis G hc hR hM k hk hmomentum N hfinite V hV i q

end
end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.concreteBlochTrialData
#print axioms BlochApprox.Harmonics.concreteBlochBand_eq_full
