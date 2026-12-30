import BlochApprox.ND.Inputs
import BlochApprox.ND.Curvature

/-! Positive semidefinite second variation and the translation directions.
We only need qualitative detection, so no Fourier diagonalization is required. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

noncomputable section
namespace BlochApprox.ND

variable {d : ℕ} {H M : ℝ}

def shiftL (a : Cell d) : Signal d →L[ℝ] Signal d :=
  LinearMap.mkContinuous
    { toFun := shift a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun v => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => v.norm_coe_le_norm (x+a))

theorem shift_add (a b : Cell d) (v : Signal d) :
    shift (a+b) v = shift a (shift b v) := by ext; simp [add_assoc]

theorem continuous_shift (v : Signal d) : Continuous (fun a => shift a v) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact v.continuous.comp (continuous_snd.add continuous_fst)

theorem shift_deriv {v : Signal d} {z : Fin d → Signal d} (h : Smooth1 v z)
    (i : Fin d) (a : Cell d) (s : ℝ) :
    HasDerivAt (fun r : ℝ => shift (a + axis i r) v) (shift (a + axis i s) (z i)) s := by
  have hd : HasDerivAt (fun r : ℝ => shift (axis i r) v) (z i) (s - s) := by
    rw [sub_self]
    exact h i
  have ht := (shiftL (a + axis i s)).hasFDerivAt.comp_hasDerivAt s (hd.comp_sub_const s s)
  change HasDerivAt (fun r : ℝ => shift (a + axis i s) (shift (axis i ↑(r-s)) v))
    (shift (a + axis i s) (z i)) s at ht
  simpa only [← shift_add,add_assoc,← axis_add,← AddCircle.coe_add,add_sub_cancel] using ht

theorem integral_shift (v : Signal d) :
    (∫ a : Cell d, shift a v) = ContinuousMap.const (Cell d) (∫ x, v x) := by
  ext x
  rw [ContinuousMap.integral_apply
    ((continuous_shift v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact integral_add_left_eq_self v x

theorem mean_deriv {v : Signal d} {z : Fin d → Signal d} (h : Smooth1 v z) (i : Fin d) :
    (∫ x, z i x) = 0 := by
  let L := WeakDual.toNormedDual (charge (fun _ : Cell d => (1:ℝ)))
  have he (w : Signal d) : L w = ∫ x, w x := by
    change charge _ w = _
    rw [charge_apply (integrable_const _)]
    simp
  have hd : HasDerivAt (fun r : ℝ => L (shift (axis i r) v)) (L (z i)) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 (h i)
  have eq (r : ℝ) : L (shift (axis i r) v) = ∫ x, v x := by
    rw [he]
    exact integral_add_right_eq_self v _
  simp_rw [eq,he] at hd
  exact hd.unique (hasDerivAt_const _ _)

/-- A linear observation annihilating all the translated derivatives only
sees the zero mode. -/
theorem invariant_linear {v : Signal d} {z : Fin d → Signal d} (h : Smooth1 v z)
    (L : Signal d →L[ℝ] ℝ) (hl : ∀ a i, L (shift a (z i)) = 0) :
    L v = L (ContinuousMap.const (Cell d) (∫ x, v x)) := by
  have single (a : Cell d) (i : Fin d) (r : UnitAddCircle) :
      L (shift (a + axis i r) v) = L (shift a v) := by
    obtain ⟨t,rfl⟩ := (QuotientAddGroup.mk_surjective (α := ℝ)
      (s := AddSubgroup.zmultiples (1:ℝ))) r
    have hd (s : ℝ) : HasDerivAt (fun u : ℝ => L (shift (a + axis i u) v)) 0 s := by
      simpa only [Function.comp_def,hl] using L.hasFDerivAt.comp_hasDerivAt s (shift_deriv h i a s)
    simpa using (is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0)
  have all (a : Cell d) : L (shift a v) = L v := by
    have aux (s : Finset (Fin d)) : L (shift (∑ i ∈ s, axis i (a i)) v) = L v := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi,add_comm,single,ih]
    have e : ∑ i, axis i (a i) = a := by
      ext j
      simp [Finset.sum_apply,axis,Pi.single_apply]
    simpa only [e] using aux Finset.univ
  rw [← integral_shift, ← L.integral_comp_comm
    ((continuous_shift v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp [all]

theorem null_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (h : ∀ x, 0 ≤ B x x) (v w : E) (hw : B w w = 0) :
    (B v + B.flip v) w = 0 := by
  by_contra hn
  let t := -(B v v + 1) / (B v + B.flip v) w
  have ht : t * (B v w + B w v) = -(B v v + 1) := div_mul_cancel₀ _ hn
  have he := h (v+t • w)
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,hw] at he
  linarith only [he,ht]

/-- For a positive semidefinite form it suffices that its null space is
translation invariant and contains the constants. -/
theorem detect_direction {D : Signal d → ℝ}
    (pos : ∀ w, 0 ≤ bend D 0 w)
    (ker : ∀ w, bend D 0 w = 0 → ∀ a, bend D 0 (shift a w) = 0)
    (flat : ∀ c : ℝ, bend D 0 (ContinuousMap.const (Cell d) c) = 0)
    {v : Signal d} {z : Fin d → Signal d} (h : Smooth1 v z)
    (hv : 0 < bend D 0 v) : ∃ i, 0 < bend D 0 (z i) := by
  by_contra! hz
  let B := fderiv ℝ (fderiv ℝ D) 0
  have hB : ∀ x, 0 ≤ B x x := pos
  have e := invariant_linear h (B v + B.flip v) (fun a i =>
    null_pair B hB v _ (ker _ (le_antisymm (hz i) (pos _)) a))
  rw [null_pair B hB v _ (flat _)] at e
  change B v v + B v v = 0 at e
  change 0 < B v v at hv
  linarith

end BlochApprox.ND
