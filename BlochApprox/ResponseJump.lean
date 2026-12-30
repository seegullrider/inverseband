import BlochApprox.ResponseCore

/-! Second differences about an arbitrary admissible source. The error is quadratic in the perturbation scale s, even for arbitrarily small s. -/

open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section
namespace BlochApprox.Harmonics.Response

local instance instResponseJumpPositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instResponseJumpLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {b s : ℝ} {x h u v w : Seq} {n : Grid} {r : Grid → ℝ}

def mix (x u v : Seq) (i : Grid) := row x (tail v) i - u 0 * tail v i

theorem mix_le {a c t : ℝ} (hx : Size x a) (hu : Bdd u c) (hv : Bdd v t) :
    Bdd (mix x u v) ((a+c)*t) := by
  intro i
  rw [mix,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add (hx.row_le hv.tail_le i) ?_)
  rw [norm_mul]
  exact mul_le_mul (hu 0) (hv.tail_le i) (norm_nonneg _) ((norm_nonneg _).trans (hu 0))

theorem change_eq (hu : Sol r b x u) (hv : Sol r b (x+h) v) (hh : Size h (b*s)) (i : Grid) :
    (v-u) i = (r i : ℂ) * (h i + (mix h (v-u) v i + mix x u (v-u) i)) := by
  rw [Pi.sub_apply,hv.eq i,hu.eq i,Pi.add_apply,row_add hu.size hh hv.cap.tail_le]
  simp only [mix,tail_sub,Pi.sub_apply,row_sub_right hu.size hv.cap.tail_le hu.cap.tail_le]
  ring

theorem jump (g : Gap r n b) (hu : Sol r b x u) (hv : Sol r b (x+h) v)
    (hs : 0 ≤ s) (hh : Size h (b*s)) :
    Bdd (v-u) (4*b*s) ∧ ∀ i, ‖(v-u) i - (r i : ℂ)*h i‖ ≤ 22*b^2*s := by
  have hb := g.pos
  have he (t : ℝ) (ht : Bdd (v-u) t) (i : Grid) :
      ‖(v-u) i - (r i : ℂ)*h i‖ ≤ (b*s+t)*(2*b)+(b+2*b)*t := by
    rw [change_eq hu hv hh i,← mul_sub,add_sub_cancel_left]
    exact (g.mul_le _ _).trans ((mix_le hh ht hv.cap).add (mix_le hu.size hu.cap ht) i)
  have hd : Bdd (v-u) (4*b*s) := by
    rw [show 4*b*s = 2*(2*b*s) by ring]
    apply (hv.cap.sub hu.cap).absorb
    intro t ht hu' i
    refine (norm_le_insert _ ((r i : ℂ)*h i)).trans ((add_le_add (he t hu' i)
      ((g.mul_le i _).trans (hh.le i))).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_right g.small ht,
      mul_le_mul_of_nonneg_right g.small (by positivity : 0 ≤ b*s)]
  exact ⟨hd,fun i => (he _ hd i).trans (by ring_nf; exact le_rfl)⟩

theorem pair_eq (hu : Sol r b x u) (hv : Sol r b (x+h) v) (hw : Sol r b (x+ -h) w)
    (hh : Size h (b*s)) (i : Grid) :
    ((v-u)+(w-u)) i = (r i : ℂ) * (mix h (v-u) (v-w) i -
      ((v-u)+(w-u)) 0 * tail w i + mix x u ((v-u)+(w-u)) i) := by
  have he := row_add_right hu.size (hv.cap.sub hu.cap).tail_le (hw.cap.sub hu.cap).tail_le i
  simp only [tail_sub] at he
  rw [Pi.add_apply,change_eq hu hv hh i,change_eq hu hw hh.neg i]
  simp only [mix,tail_add,tail_sub,row_neg,Pi.add_apply,Pi.sub_apply,
    row_sub_right hh hv.cap.tail_le hw.cap.tail_le,he,Pi.neg_apply]
  ring

theorem pair_bound (g : Gap r n b) (hu : Sol r b x u) (hv : Sol r b (x+h) v)
    (hw : Sol r b (x+ -h) w) (hs : 0 ≤ s) (hh : Size h (b*s)) :
    Bdd ((v-u)+(w-u)) (80*b^2*s^2) := by
  have hb := g.pos
  have hvu := (jump g hu hv hs hh).1
  have hwu := (jump g hu hw hs hh.neg).1
  have hvw : Bdd (v-w) (4*b*s + 4*b*s) := by
    simpa only [sub_sub_sub_cancel_right] using hvu.sub hwu
  rw [show 80*b^2*s^2 = 2*(40*b^2*s^2) by ring]
  apply (hvu.add hwu).absorb
  intro t ht hcap i
  rw [pair_eq hu hv hw hh i]
  refine (g.mul_le i _).trans ((norm_add_le _ _).trans
    ((add_le_add ((norm_sub_le _ _).trans (add_le_add (mix_le hh hvu hvw i) (show _ ≤ t*(2*b) from ?_)))
    (mix_le hu.size hu.cap hcap i)).trans ?_))
  · rw [norm_mul]; exact mul_le_mul (hcap 0) (hw.cap.tail_le i) (norm_nonneg _) ht
  · nlinarith [mul_le_mul_of_nonneg_right g.small ht]

theorem pair_expansion (g : Gap r n b) (hu : Sol r b x u) (hv : Sol r b (x+h) v)
    (hw : Sol r b (x+ -h) w) (hs : 0 ≤ s) (hh : Size h (b*s)) :
    ‖(v 0-u 0)+(w 0-u 0) - 2*(h (-n)*((r n : ℂ)*h n))‖ ≤ 126*b^3*s^2 := by
  have hb := g.pos
  have e1 := g.residual (f := h) hh.le (by positivity : 0 ≤ 22*b^2*s) (jump g hu hv hs hh).2
  have e2 := g.residual (f := -h) hh.neg.le (by positivity : 0 ≤ 22*b^2*s) (jump g hu hw hs hh.neg).2
  have hx := hu.size.row_le (pair_bound g hu hv hw hs hh).tail_le 0
  have ht := (g.mul_le n _).trans (hh.le n)
  have ht' := (g.mul_le n _).trans (hh.neg.le n)
  have hvu := (jump g hu hv hs hh).1
  have hwu := (jump g hu hw hs hh.neg).1
  have h1 := hh.row_le e1 0
  have h2 := hh.row_le e2 0
  rw [row_sub_right hh hvu.tail_le (Bdd.spike_le n ht), row_spike] at h1
  rw [row_sub_right hh hwu.tail_le (Bdd.spike_le n ht'), row_spike] at h2
  rw [tail_add,row_add_right hu.size hvu.tail_le hwu.tail_le] at hx
  rw [tail_sub,row_sub_right hh hv.cap.tail_le hu.cap.tail_le] at h1
  rw [tail_sub,row_sub_right hh hw.cap.tail_le hu.cap.tail_le,Pi.neg_apply] at h2
  rw [tail_sub,tail_sub,row_sub_right hu.size hv.cap.tail_le hu.cap.tail_le,
    row_sub_right hu.size hw.cap.tail_le hu.cap.tail_le] at hx
  have hh' := (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add h1 h2)) hx)
  refine le_trans (le_of_eq (congrArg Norm.norm ?_)) (hh'.trans (by ring_nf; exact le_rfl))
  rw [hv.energy g, hw.energy g, hu.energy g,Pi.add_apply,Pi.add_apply,
    row_add hu.size hh hv.cap.tail_le,row_add hu.size hh.neg hw.cap.tail_le,row_neg,Pi.neg_apply]
  ring

end BlochApprox.Harmonics.Response

#print axioms BlochApprox.Harmonics.Response.jump
#print axioms BlochApprox.Harmonics.Response.pair_expansion
