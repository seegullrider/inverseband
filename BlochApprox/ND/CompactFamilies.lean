import BlochApprox.ND.Reduced

/-! Bounded linear and bilinear operations on continuous fields over a compact set. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

section Lift

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def constantL : E →L[ℝ] C(K,E) :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const K
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun v => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => le_rfl)

def liftL (A : E →L[ℝ] F) : C(K,E) →L[ℝ] C(K,F) :=
  LinearMap.mkContinuous (ContinuousLinearMap.compLeftContinuous ℝ K A) ‖A‖ (fun u =>
    (ContinuousMap.norm_le _ (by positivity)).mpr fun k =>
      (A.le_opNorm (u k)).trans (mul_le_mul_of_nonneg_left
        (u.norm_coe_le_norm k) (norm_nonneg _)))

def liftB (A : E →L[ℝ] F →L[ℝ] G) : C(K,E) →L[ℝ] C(K,F) →L[ℝ] C(K,G) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (u : C(K,E)) (v : C(K,F)) =>
      (⟨fun k => A (u k) (v k),(A.continuous.comp u.continuous).clm_apply v.continuous⟩ : C(K,G)))
      (by intro u v w; ext k; simp)
      (by intro a u v; ext k; simp)
      (by intro u v w; ext k; simp)
      (by intro a u v; ext k; simp))
    ‖A‖ (fun u v => by
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun k => ?_
      exact (A.le_opNorm₂ (u k) (v k)).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm k) (norm_nonneg A))
        (v.norm_coe_le_norm k) (norm_nonneg _) (by positivity)))

end Lift

abbrev Family (K : Type*) [TopologicalSpace K] (d : ℕ) := C(K,Modes d)

def familyOp : Signal d →L[ℝ] Family K d →L[ℝ] Family K d :=
  let A : Signal d →L[ℝ] Modes d →L[ℝ] Modes d :=
    (ContinuousLinearMap.restrictScalarsL ℂ (Modes d) (Modes d) ℝ ℝ).comp potential
  (liftB A).comp constantL

def familyR (B : BasisD d) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (k : C(K,Mom d)) :
    Family K d →L[ℝ] Family K d :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun x => reduced B c hδ (k x) (u x),
        reduced_continuous B c hδ k.continuous u.continuous⟩
      map_add' := by intro u v; ext x; simp
      map_smul' := by intro a u; ext x; simp [← Complex.coe_smul] }
    δ⁻¹ (fun u => by
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
      exact (reduced_bound B c hδ (k x) (u x)).trans
        (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm x) (by positivity)))

theorem familyOp_apply (v : Signal d) (u : Family K d) (x : K) :
    familyOp v u x = op v (u x) := rfl

theorem familyR_apply (B : BasisD d) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (k : C(K,Mom d))
    (u : Family K d) (x : K) :
    familyR B c hδ k u x = reduced B c hδ (k x) (u x) := rfl

end BlochApprox.ND
