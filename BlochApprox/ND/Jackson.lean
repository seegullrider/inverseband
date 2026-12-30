import BlochApprox.ND.Chord
import BlochApprox.ND.Convolution
import BlochApprox.ND.Reflection

/-! A tensor Jackson estimate from coordinate second differences, obtained
by averaging over one reflection at a time. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

noncomputable section
namespace BlochApprox.ND

variable {d : ℕ} {H M : ℝ}

open BlochApprox.Harmonics.SineKernel

def partialAverage (p : ℕ) (G : Signal d) (x : Cell d) (s : Finset (Fin d)) :=
  ∫ y, tensor d p y * G (x + step s y)

theorem partial_step (p : ℕ) (G : Signal d) (x : Cell d)
    {A : ℝ} (hA : 0 ≤ A)
    (hs : ∀ (i : Fin d) (x : Cell d) (t : UnitAddCircle),
      ‖G (x + axis i t) + G (x + axis i (-t)) - 2 * G x‖ ≤ 2*A * defect1 t)
    {s : Finset (Fin d)} {i : Fin d} (hi : i ∉ s) :
    ‖partialAverage p G x (insert i s) - partialAverage p G x s‖ ≤ A * factor p := by
  let F := fun (r : Finset (Fin d)) (y : Cell d) => tensor d p y * G (x + step r y)
  have hf (r : Finset (Fin d)) : Continuous (F r) :=
    (tensor d p).continuous.mul (G.continuous.comp (continuous_const.add (step_continuous r)))
  let r := insert i s
  let D := fun y => (F r (reflect i y) + F r y) - 2 * F s y
  have h₁ := ((hf r).comp (reflect_continuous i)).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  have h₂ (t) := (hf t).integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.of_compactSpace _)
  have he : (∫ y, D y) = 2 * (partialAverage p G x r - partialAverage p G x s) := by
    unfold D
    rw [integral_sub (f := fun y => F r (reflect i y) + F r y) (h₁.add (h₂ r))
      ((h₂ s).const_mul 2),integral_add (f := fun y => F r (reflect i y)) h₁ (h₂ r),
      integral_const_mul,reflect_integral]
    change (∫ y, F r y) + (∫ y, F r y) - 2 * (∫ y, F s y) =
      2 * ((∫ y, F r y) - ∫ y, F s y)
    ring
  have hd (y : Cell d) : ‖D y‖ ≤ 2 * A * (tensor d p y * defect1 (y i)) := by
    obtain ⟨e₁,e₂⟩ := step_pair hi y
    have eq : D y = tensor d p y * (G ((x + step s y) + axis i (y i)) +
        G ((x + step s y) + axis i (-y i)) - 2 * G (x + step s y)) := by
      simp only [D,F,r,tensor_reflect,e₁,e₂,add_assoc]
      ring
    rw [eq,norm_mul,Real.norm_of_nonneg (tensor_nonneg _ _),mul_left_comm (2*A)]
    exact mul_le_mul_of_nonneg_left (hs _ _ _) (tensor_nonneg _ _)
  have ht := ((tensor d p).continuous.mul (defect1_continuous.comp
    (continuous_apply i))).integrable_of_hasCompactSupport (μ := volume)
      (HasCompactSupport.of_compactSpace _)
  have hl := norm_integral_le_of_norm_le (f := D) (ht.const_mul (2*A)) (ae_of_all _ hd)
  rw [integral_const_mul,he,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hl
  have ht' := mul_le_mul_of_nonneg_left (tensor_defect p i) (by positivity : 0 ≤ 2*A)
  change ‖partialAverage p G x r - partialAverage p G x s‖ ≤ _
  linarith only [hl.trans ht']

theorem jackson_of_bound {G : Signal d} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ (i : Fin d) (x : Cell d) (t : UnitAddCircle),
      ‖G (x + axis i t) + G (x + axis i (-t)) - 2 * G x‖ ≤ 2*C * defect1 t)
    (p : ℕ) : ‖field (tensor d p) G - G‖ ≤ d * C * factor p := by
  have ht : 0 ≤ factor p := by unfold factor; positivity
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  have est (s : Finset (Fin d)) :
      ‖partialAverage p G x s - G x‖ ≤ s.card * C * factor p := by
    induction s using Finset.induction_on with
    | empty =>
      simp [partialAverage,step,integral_mul_const,tensor_normalized]
    | @insert i s hi ih =>
      refine (norm_sub_le_norm_sub_add_norm_sub _ (partialAverage p G x s) _).trans
        ((add_le_add (partial_step p G x hC hc hi) ih).trans_eq ?_)
      rw [Finset.card_insert_of_not_mem hi,Nat.cast_add,Nat.cast_one]
      ring
  have he : field (tensor d p) G x = partialAverage p G x Finset.univ := by
    simp only [field_comm,partialAverage,step_all,sub_eq_add_neg]
  rw [ContinuousMap.sub_apply,he]
  simpa using est Finset.univ

theorem jackson {G : Signal d} (h : PureC2 G) :
    ∃ A ≥ 0, ∀ p : ℕ, ‖field (tensor d p) G - G‖ ≤ A * factor p := by
  obtain ⟨C,hC,hc⟩ := axis_bound h
  exact ⟨d*C,by positivity,jackson_of_bound hC hc⟩

end BlochApprox.ND
