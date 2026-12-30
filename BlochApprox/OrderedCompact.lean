import BlochApprox.PositiveCompact

/-! Finite prefixes of the ordered spectrum of a strictly positive compact operator. -/

open Set
open scoped InnerProductSpace BigOperators

noncomputable section

namespace BlochApprox.Harmonics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem mem_orthogonal_span_family {ι : Type*} [Fintype ι] (u : ι → E) (x : E) :
    x ∈ (Submodule.span ℂ (range u))ᗮ ↔ ∀ j, ⟪u j, x⟫_ℂ = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h j => h _ (Submodule.subset_span (mem_range_self j)), ?_⟩
  intro h v hv
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hv
  simp [sum_inner, inner_smul_left, h]

/-- An n+1 dimensional trial space has a nonzero vector annihilated by n scalar conditions. -/
theorem exists_nonzero_condition_kernel {D : Type*} [AddCommGroup D] [Module ℂ D]
    {n : ℕ} (hD : n < Module.finrank ℂ D) (L : D →ₗ[ℂ] (Fin n → ℂ)) :
    ∃ x : D, x ≠ 0 ∧ L x = 0 := by
  by_contra! hh
  have hi : Function.Injective L := LinearMap.ker_eq_bot.1
    (LinearMap.ker_eq_bot'.2 (fun x hx => of_not_not fun hn => hh x hn hx))
  have hf := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_fin_fun] at hf
  omega

def prefixConditions {D : Type*} [AddCommGroup D] [Module ℂ D] {n : ℕ}
    (u : Fin n → E) (L : D →ₗ[ℂ] E) : D →ₗ[ℂ] (Fin n → ℂ) :=
  LinearMap.pi fun j => (innerₛₗ ℂ (u j)).comp L

theorem orthogonal_vector_in_space {D : Type*} [AddCommGroup D] [Module ℂ D] {n : ℕ}
    (hD : n < Module.finrank ℂ D) (u : Fin n → E) (L : D →ₗ[ℂ] E) :
    ∃ x : D, x ≠ 0 ∧ ∀ j, ⟪u j, L x⟫_ℂ = 0 := by
  obtain ⟨x, hn, hx⟩ := exists_nonzero_condition_kernel hD (prefixConditions u L)
  exact ⟨x, hn, fun j => congrFun hx j⟩

/-- An orthonormal list, with the remaining Rayleigh bound at every index.
The bound includes the whole orthogonal complement, including any repeated eigenspace. -/
structure CompactEigenPrefix (A : E →L[ℂ] E) (n : ℕ) where
  vector : Fin n → E
  value : Fin n → ℝ
  orthonormal : Orthonormal ℂ vector
  pos : ∀ i, 0 < value i
  eigen : ∀ i, A (vector i) = (value i : ℂ) • vector i
  remaining : ∀ (i : Fin n) (x : E),
    (∀ j : Fin n, j < i → ⟪vector j, x⟫_ℂ = 0) →
      (⟪x, A x⟫_ℂ).re ≤ value i * ‖x‖ ^ 2

theorem orthonormal_inner_self {ι : Type*} {v : ι → E} (hv : Orthonormal ℂ v) (i : ι) :
    ⟪v i, v i⟫_ℂ = 1 := by
  classical
  simpa only [if_pos rfl] using (orthonormal_iff_ite.1 hv i i)

theorem CompactEigenPrefix.antitone {A : E →L[ℂ] E} {n : ℕ}
    (p : CompactEigenPrefix A n) : Antitone p.value := by
  intro i j hij
  have h := p.remaining i (p.vector j) fun l hl => p.orthonormal.2
    (show l ≠ j from (lt_of_lt_of_le hl hij).ne)
  rw [p.eigen, inner_smul_right, orthonormal_inner_self p.orthonormal, mul_one, Complex.ofReal_re,
    p.orthonormal.1, one_pow, mul_one] at h
  exact h

private theorem span_ne_top (hE : ¬ FiniteDimensional ℂ E) {n : ℕ} (u : Fin n → E) :
    Submodule.span ℂ (range u) ≠ ⊤ := by
  let W := Submodule.span ℂ (range u)
  letI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (finite_range u)
  intro hw
  apply hE
  let e : W ≃ₗ[ℂ] E := (LinearEquiv.ofEq W ⊤ hw).trans Submodule.topEquiv
  exact FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective

theorem exists_compact_eigenPrefix (hE : ¬ FiniteDimensional ℂ E) (A : E →L[ℂ] E)
    (hc : IsCompactOperator A) (hs : A.toLinearMap.IsSymmetric)
    (hp : ∀ x, x ≠ 0 → 0 < (⟪x, A x⟫_ℂ).re) (n : ℕ) :
    Nonempty (CompactEigenPrefix A n) := by
  induction n with
  | zero =>
    exact ⟨⟨Fin.elim0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
  | succ n ih =>
    obtain ⟨p⟩ := ih
    let W := Submodule.span ℂ (range p.vector)
    let S := Wᗮ
    letI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (finite_range p.vector)
    letI : Nontrivial S := Submodule.nontrivial_iff_ne_bot.2
      (fun h => span_ne_top hE p.vector (Submodule.orthogonal_eq_bot_iff.1 h))
    have hi (x : E) (hx : x ∈ S) : A x ∈ S := by
      apply (mem_orthogonal_span_family p.vector _).2
      intro j
      rw [← show ⟪A (p.vector j), x⟫_ℂ = ⟪p.vector j, A x⟫_ℂ from hs _ _,
        p.eigen, inner_smul_left, (mem_orthogonal_span_family p.vector x).1 hx j, mul_zero]
    let L : S →L[ℂ] S := (A.comp S.subtypeL).codRestrict S (fun x => hi x x.property)
    have hL : IsCompactOperator L := by
      change IsCompactOperator (A.toLinearMap.restrict hi)
      exact hc.restrict (f := A.toLinearMap) hi W.isClosed_orthogonal
    have hLs : L.toLinearMap.IsSymmetric := fun x y => hs (x : E) (y : E)
    have hLp (x : S) (hx : x ≠ 0) : 0 < (⟪x, L x⟫_ℂ).re :=
      hp (x : E) fun h => hx (Subtype.ext h)
    obtain ⟨a, v, ha, hv, he, hr⟩ := compact_top_eigen L hL hLs hLp
    have horth : ∀ j, ⟪p.vector j, (v : E)⟫_ℂ = 0 :=
      (mem_orthogonal_span_family p.vector v).1 v.property
    refine ⟨⟨Fin.snoc p.vector (v : E), Fin.snoc p.value a, ?_, ?_, ?_, ?_⟩⟩
    · constructor
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last]
          exact hv
        · rw [Fin.snoc_castSucc]
          exact p.orthonormal.1 j
      · intro i j
        refine Fin.lastCases ?_ (fun i => ?_) i <;>
          refine Fin.lastCases ?_ (fun j => ?_) j <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
        · intro h
          exact (h rfl).elim
        · intro _
          exact inner_eq_zero_symm.1 (horth j)
        · intro _
          exact horth i
        · intro h
          exact p.orthonormal.2 (fun hij => h (congrArg Fin.castSucc hij))
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using ha
      · simpa only [Fin.snoc_castSucc] using p.pos j
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]
        exact congrArg Subtype.val he
      · simpa only [Fin.snoc_castSucc] using p.eigen j
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]
        intro x hx
        have hmem : x ∈ S := (mem_orthogonal_span_family p.vector _).2 fun j => by
          simpa only [Fin.snoc_castSucc] using hx j.castSucc (Fin.castSucc_lt_last j)
        exact hr ⟨x, hmem⟩
      · simp only [Fin.snoc_castSucc]
        intro x hx
        exact p.remaining i x fun j hj => by
          simpa only [Fin.snoc_castSucc] using hx j.castSucc (by exact hj)

end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.exists_compact_eigenPrefix
