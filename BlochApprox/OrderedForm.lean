import BlochApprox.OrderedCompact

/-! Min-max on the full form domain and eigenvalue ordering with multiplicity. -/

open Set
open scoped InnerProductSpace BigOperators ComplexConjugate

noncomputable section

namespace BlochApprox.Harmonics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem reInner_flip (x y : E) : (⟪x, y⟫_ℂ).re = (⟪y, x⟫_ℂ).re := by
  rw [← inner_conj_symm y x, Complex.conj_re]

theorem reInner_weighted_sum {ι : Type*} [Fintype ι] {v : ι → E}
    (hv : Orthonormal ℂ v) (t : ι → ℂ) (a : ι → ℝ) :
    (⟪∑ i, t i • v i, ∑ i, ((a i : ℂ) * t i) • v i⟫_ℂ).re =
      ∑ i, a i * ‖t i‖ ^ 2 := by
  rw [hv.inner_sum t (fun i => (a i : ℂ) * t i) Finset.univ]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (conj (t i) * ((a i : ℂ) * t i)).re = _
  rw [show conj (t i) * ((a i : ℂ) * t i) =
    (a i : ℂ) * (conj (t i) * t i) by ring, ← Complex.normSq_eq_conj_mul_self,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem orthonormal_sum_norm_sq {ι : Type*} [Fintype ι] {v : ι → E}
    (hv : Orthonormal ℂ v) (t : ι → ℂ) :
    ‖∑ i, t i • v i‖ ^ 2 = ∑ i, ‖t i‖ ^ 2 := by
  have h := reInner_weighted_sum hv t (fun _ => 1)
  simp only [Complex.ofReal_one, one_mul] at h
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).trans h

/-- True if the spectrum below or at t supplies n+1 mutually orthogonal
unit eigenvectors. Repeated eigenvalues are counted by eigenspace dimension. -/
def eigenCountLE (H : E →ₗ.[ℂ] E) (s : ℝ) (n : ℕ) (t : ℝ) : Prop :=
  ∃ (v : Fin (n + 1) → H.domain) (a : Fin (n + 1) → ℝ),
    Orthonormal ℂ (fun i => (v i : E)) ∧
    ∀ i, H (v i) = ((a i + s : ℝ) : ℂ) • (v i : E) ∧ a i ≤ t

/-- The n-th eigenvalue (zero based) of the shifted operator, with the shift removed. -/
def orderedOperatorBand (H : E →ₗ.[ℂ] E) (s : ℝ) (n : ℕ) : ℝ :=
  sInf {t | eigenCountLE H s n t}

theorem countLE_inverse_iff {R : E →L[ℂ] E} (hi : Function.Injective R)
    (hp : ∀ x, x ≠ 0 → 0 < (⟪x, R x⟫_ℂ).re)
    {n : ℕ} (p : CompactEigenPrefix R (n + 1)) (s t : ℝ) :
    eigenCountLE (inversePMap R hi) s n t ↔ (p.value (Fin.last n))⁻¹ - s ≤ t := by
  classical
  let a := p.value (Fin.last n)
  have ha : 0 < a := p.pos _
  constructor
  · rintro ⟨v, b, hv, he⟩
    by_contra! ht
    let u := fun i => (v i : E)
    have hR (i : Fin (n + 1)) : R (u i) = (((b i + s)⁻¹ : ℝ) : ℂ) • u i := by
      have h := inversePMap_left R hi (v i)
      rw [(he i).1, map_smul] at h
      have hn : u i ≠ 0 := hv.ne_zero i
      have hne : ((b i + s : ℝ) : ℂ) ≠ 0 := by
        intro hzero
        rw [hzero, zero_smul] at h
        exact hn h.symm
      change (↑(b i + s) : ℂ) • R (u i) = u i at h
      rw [Complex.ofReal_inv]
      calc
        R (u i) = ((b i + s : ℝ) : ℂ)⁻¹ • (((b i + s : ℝ) : ℂ) • R (u i)) := by
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = _ := by rw [h]
    have hpos (i : Fin (n + 1)) : 0 < b i + s := by
      have h := hp (u i) (hv.ne_zero i)
      rw [hR, inner_smul_right, orthonormal_inner_self hv i, mul_one, Complex.ofReal_re] at h
      exact inv_pos.mp h
    have hgt (i : Fin (n + 1)) : a < (b i + s)⁻¹ := by
      have h : b i + s < a⁻¹ := by linarith [(he i).2, ht]
      simpa only [inv_inv] using (inv_lt_inv₀ (inv_pos.2 ha) (hpos i)).2 h
    let W := Submodule.span ℂ (range u)
    have hdim : n < Module.finrank ℂ W := by
      rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin]
      omega
    obtain ⟨x, hx, hxorth⟩ := orthogonal_vector_in_space hdim
      (fun j : Fin n => p.vector j.castSucc) W.subtype
    obtain ⟨γ, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 x.property
    have hxE : (x : E) ≠ 0 := fun h => hx (Subtype.ext h)
    have hn : 0 < ‖(x : E)‖ ^ 2 := pow_pos (norm_pos_iff.2 hxE) _
    have hcomb : R (x : E) = ∑ i, ((((b i + s)⁻¹ : ℝ) : ℂ) * γ i) • u i := by
      rw [← hg, map_sum]
      simp only [map_smul, hR, smul_smul, mul_comm]
    have hq : (⟪(x : E), R (x : E)⟫_ℂ).re = ∑ i, (b i + s)⁻¹ * ‖γ i‖ ^ 2 := by
      rw [hcomb, ← hg]
      exact reInner_weighted_sum hv γ _
    have hnorm : ‖(x : E)‖ ^ 2 = ∑ i, ‖γ i‖ ^ 2 := hg ▸ orthonormal_sum_norm_sq hv γ
    have hu := p.remaining (Fin.last n) (x : E) fun j hj => by
      refine Fin.lastCases ?_ (fun j' _ => hxorth j') j hj
      exact fun h => (lt_irrefl _ h).elim
    change (⟪(x : E), R (x : E)⟫_ℂ).re ≤ a * ‖(x : E)‖ ^ 2 at hu
    have hnonzero : ∃ i, 0 < ‖γ i‖ ^ 2 := by
      by_contra! hz
      have h := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hz i)
      rw [← hnorm] at h
      linarith
    obtain ⟨i, hgi⟩ := hnonzero
    have hl : a * (∑ j, ‖γ j‖ ^ 2) < ∑ j, (b j + s)⁻¹ * ‖γ j‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_lt_sum
      · exact fun j _ => mul_le_mul_of_nonneg_right (hgt j).le (sq_nonneg _)
      · exact ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_right (hgt i) hgi⟩
    rw [← hnorm, ← hq] at hl
    exact (not_lt_of_ge hu) hl
  · intro ht
    have hx (i : Fin (n + 1)) := (inversePMap_eigenpair_iff R hi (p.vector i)
      (by exact_mod_cast (p.pos i).ne')).1 (p.eigen i)
    choose v hv hH using hx
    refine ⟨v, fun i => (p.value i)⁻¹ - s, ?_, fun i => ⟨?_, ?_⟩⟩
    · simpa only [hv] using p.orthonormal
    · rw [sub_add_cancel, Complex.ofReal_inv, hv]
      exact hH i
    · exact (sub_le_sub_right (inv_anti₀ ha (p.antitone (Fin.le_last i))) s).trans ht

theorem orderedOperatorBand_inverse {R : E →L[ℂ] E} (hi : Function.Injective R)
    (hp : ∀ x, x ≠ 0 → 0 < (⟪x, R x⟫_ℂ).re)
    {n : ℕ} (p : CompactEigenPrefix R (n + 1)) (s : ℝ) :
    orderedOperatorBand (inversePMap R hi) s n = (p.value (Fin.last n))⁻¹ - s := by
  unfold orderedOperatorBand
  have h : {t | eigenCountLE (inversePMap R hi) s n t} = Ici ((p.value (Fin.last n))⁻¹ - s) :=
    Set.ext fun t => countLE_inverse_iff hi hp p s t
  rw [h, csInf_Ici]

abbrev FormSpaces (D : Submodule ℂ E) (n : ℕ) :=
  {T : Submodule ℂ D // Module.finrank ℂ T = n + 1}

abbrev FormUnit (D : Submodule ℂ E) {n : ℕ} (T : FormSpaces D n) :=
  {v : T.1 // ‖v‖ = 1}

def formMinmax (D : Submodule ℂ E) (F : LinearMap.BilinForm ℝ D) (s : ℝ) (n : ℕ) : ℝ :=
  sInf (range fun T : FormSpaces D n =>
    sSup (range fun x : FormUnit D T => F (x.val : D) (x.val : D) - s))

theorem formMinmax_eq_prefix (D : Submodule ℂ E) (F : LinearMap.BilinForm ℝ D)
    (hF : F.IsSymm) (hpos : ∀ x, 0 ≤ F x x)
    (R : E →L[ℂ] E) (J : E →ₗ[ℂ] D) (hJ : ∀ x, (J x : E) = R x)
    (hRep : ∀ v x, F v (J x) = (⟪(v : E), x⟫_ℂ).re)
    (s : ℝ) (n : ℕ) (p : CompactEigenPrefix R (n + 1))
    (hbdd : ∀ T : FormSpaces D n,
      BddAbove (range fun x : FormUnit D T => F (x.val : D) (x.val : D) - s)) :
    formMinmax D F s n = (p.value (Fin.last n))⁻¹ - s := by
  classical
  let a := p.value (Fin.last n)
  have ha : 0 < a := p.pos _
  let value := fun T : FormSpaces D n =>
    sSup (range fun x : FormUnit D T => F (x.val : D) (x.val : D) - s)
  have hlo (T : FormSpaces D n) : a⁻¹ - s ≤ value T := by
    have hd : n < Module.finrank ℂ T.val := by rw [T.property]; omega
    obtain ⟨x, hx, horth⟩ := orthogonal_vector_in_space hd
      (fun j : Fin n => p.vector j.castSucc) (D.subtype.comp T.val.subtype)
    let v : T.val := ((‖x‖⁻¹ : ℝ) : ℂ) • x
    have hv : ‖v‖ = 1 := by
      change ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1
      have h := norm_smul ((‖x‖⁻¹ : ℝ) : ℂ) x
      rw [h, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
    let w : D := v
    let z : E := w
    have hz : ‖z‖ = 1 := hv
    have horth' (j : Fin n) : ⟪p.vector j.castSucc, z⟫_ℂ = 0 := by
      have hzero : ⟪p.vector j.castSucc, D.subtype (x.val : D)⟫_ℂ = 0 := horth j
      change ⟪p.vector j.castSucc, ((‖x‖⁻¹ : ℝ) : ℂ) • D.subtype (x.val : D)⟫_ℂ = 0
      rw [inner_smul_right, hzero, mul_zero]
    have hu := p.remaining (Fin.last n) z fun j hj => by
      refine Fin.lastCases ?_ (fun j' _ => horth' j') j hj
      exact fun h => (lt_irrefl _ h).elim
    have hu' : F (J z) (J z) ≤ a := by
      rw [hRep, hJ, reInner_flip (R z) z]
      simpa only [hz, one_pow, mul_one] using hu
    have hh := F.apply_sq_le_of_symm hpos hF w (J z)
    have he : F w (J z) = 1 := by
      rw [hRep]
      change (⟪z, z⟫_ℂ).re = 1
      have h : (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 := (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) z).symm
      rw [h, hz, one_pow]
    rw [he, one_pow] at hh
    have hlow := (inv_le_iff_one_le_mul₀ ha).2
      (hh.trans (mul_le_mul_of_nonneg_left hu' (hpos w)))
    exact (sub_le_sub_right hlow s).trans (le_csSup (hbdd T)
      (mem_range_self (⟨v, hv⟩ : FormUnit D T)))
  let z := fun i : Fin (n + 1) => (((p.value i)⁻¹ : ℝ) : ℂ) • p.vector i
  let w := fun i => J (z i)
  have hw (i : Fin (n + 1)) : (w i : E) = p.vector i := by
    rw [hJ]
    change R ((((p.value i)⁻¹ : ℝ) : ℂ) • p.vector i) = _
    rw [map_smul, p.eigen, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (p.pos i).ne',
      Complex.ofReal_one, one_smul]
  have hli : LinearIndependent ℂ w := LinearIndependent.of_comp D.subtype (by
    have he : D.subtype ∘ w = p.vector := funext hw
    rw [he]
    exact p.orthonormal.linearIndependent)
  let T : FormSpaces D n := ⟨Submodule.span ℂ (range w), by
    rw [finrank_span_eq_card hli, Fintype.card_fin]⟩
  have hhi : value T ≤ a⁻¹ - s := by
    apply csSup_le
    · obtain ⟨i⟩ : Nonempty (Fin (n + 1)) := ⟨Fin.last n⟩
      have hn : ‖w i‖ = 1 := by
        change ‖(w i : E)‖ = 1
        rw [hw, p.orthonormal.1]
      exact ⟨_, mem_range_self (⟨⟨w i, Submodule.subset_span (mem_range_self i)⟩, hn⟩ : FormUnit D T)⟩
    · rintro _ ⟨x, rfl⟩
      let y : D := x.val
      have hy : ‖(y : E)‖ = 1 := x.property
      obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 x.val.property
      let q := ∑ i, γ i • z i
      have hJoy : J q = y := by
        rw [map_sum]
        simpa only [map_smul] using hγ
      have hcomb : (y : E) = ∑ i, γ i • p.vector i := by
        have h := congrArg D.subtype hγ
        rw [map_sum] at h
        simp only [map_smul] at h
        change (∑ i, γ i • (w i : E)) = (y : E) at h
        simpa only [hw] using h.symm
      have hQ : F y y = ∑ i, (p.value i)⁻¹ * ‖γ i‖ ^ 2 := by
        conv_lhs => rw [← hJoy, hRep]
        rw [hJoy, hcomb]
        have he (i : Fin (n + 1)) : γ i • z i =
            ((((p.value i)⁻¹ : ℝ) : ℂ) * γ i) • p.vector i := by
          change γ i • ((((p.value i)⁻¹ : ℝ) : ℂ) • p.vector i) = _
          exact (smul_smul (γ i) (((p.value i)⁻¹ : ℝ) : ℂ) (p.vector i)).trans
            (congrArg (fun b : ℂ => b • p.vector i) (mul_comm _ _))
        simp only [q, he]
        exact reInner_weighted_sum p.orthonormal γ _
      have hh : F y y ≤ a⁻¹ := by
        have hn : (∑ i, ‖γ i‖ ^ 2) = 1 := by
          rw [← orthonormal_sum_norm_sq p.orthonormal, ← hcomb, hy, one_pow]
        calc
          F y y = ∑ i, (p.value i)⁻¹ * ‖γ i‖ ^ 2 := hQ
          _ ≤ a⁻¹ * (∑ i, ‖γ i‖ ^ 2) := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (inv_anti₀ ha (p.antitone (Fin.le_last i))) (sq_nonneg _)
          _ = a⁻¹ := by rw [hn, mul_one]
      exact sub_le_sub_right hh s
  have hb : BddBelow (range value) := ⟨a⁻¹ - s, by rintro _ ⟨u, rfl⟩; exact hlo u⟩
  change sInf (range value) = a⁻¹ - s
  exact le_antisymm ((csInf_le hb (mem_range_self T)).trans hhi)
    (le_csInf ⟨value T, mem_range_self T⟩ (by rintro _ ⟨u, rfl⟩; exact hlo u))

end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.orderedOperatorBand_inverse
#print axioms BlochApprox.Harmonics.formMinmax_eq_prefix
