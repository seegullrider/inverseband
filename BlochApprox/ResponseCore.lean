import BlochApprox.ResponseBase

/-! The normalized state stores the eigenvalue deficit at index 0 and the nonzero eigenvector coefficients elsewhere. A single mode n may have order-one inverse gap. -/

open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section
namespace BlochApprox.Harmonics.Response

local instance instResponseCorePositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instResponseCoreLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {b s : ℝ} {x h u v w : Seq} {n : Grid} {r : Grid → ℝ}

theorem Bdd.absorb {a c : ℝ} (hu : Bdd u c)
    (step : ∀ t, 0 ≤ t → Bdd u t → Bdd u (a+t/2)) : Bdd u (2*a) := by
  have hb : BddAbove (range fun i => ‖u i‖) := ⟨c, by rintro _ ⟨i,rfl⟩; exact hu i⟩
  let t := sSup (range fun i => ‖u i‖)
  have hh : Bdd u t := fun i => le_csSup hb (mem_range_self i)
  have ht := step t ((norm_nonneg _).trans (hh 0)) hh
  have hl : t ≤ a+t/2 := csSup_le ⟨_,mem_range_self 0⟩ (by rintro _ ⟨i,rfl⟩; exact ht i)
  exact hh.mono (by linarith)

structure Gap (r : Grid → ℝ) (n : Grid) (b : ℝ) : Prop where
  nz : n ≠ 0
  zero : r 0 = 1
  unit : ∀ i, |r i| ≤ 1
  other : ∀ i, i ≠ 0 → i ≠ n → |r i| ≤ b
  pos : 0 ≤ b
  small : b ≤ 1/32

structure Sol (r : Grid → ℝ) (b : ℝ) (x u : Seq) : Prop where
  size : Size x b
  cap : Bdd u (2*b)
  eq : ∀ i, u i = (r i : ℂ) * (x i + row x (tail u) i - u 0 * tail u i)

def spike (n : Grid) (z : ℂ) (i : Grid) : ℂ := if i = n then z else 0

theorem row_spike (n : Grid) (z : ℂ) (x : Seq) : row x (spike n z) 0 = x (-n) * z := by
  unfold row
  rw [tsum_eq_single (-n)]
  · simp [spike]
  · intro j hj
    simp [spike, show -j ≠ n from fun he => hj (by rw [← he, neg_neg])]

theorem Bdd.spike_le (n : Grid) {z : ℂ} {a : ℝ} (hz : ‖z‖ ≤ a) : Bdd (spike n z) a := by
  intro i
  unfold spike
  split
  · exact hz
  · rw [norm_zero]; exact (norm_nonneg _).trans hz

theorem Gap.mul_le (g : Gap r n b) (i : Grid) (z : ℂ) : ‖(r i : ℂ) * z‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (g.unit i)

theorem norm_le_insert (z t : ℂ) : ‖z‖ ≤ ‖z-t‖ + ‖t‖ := by
  simpa only [sub_add_cancel] using norm_add_le (z-t) t

theorem Gap.residual (g : Gap r n b) {f z : Seq} {a t : ℝ}
    (hf : Bdd f a) (ht : 0 ≤ t)
    (hr : ∀ i, ‖z i - (r i : ℂ) * f i‖ ≤ t) :
    Bdd (tail z - spike n ((r n : ℂ)*f n)) (t+b*a) := by
  intro i
  have ha := (norm_nonneg _).trans (hf i)
  have hb := g.pos
  by_cases hi : i = 0
  · simp only [hi,Pi.sub_apply,tail_zero,spike,if_neg g.nz.symm,sub_zero,norm_zero]
    positivity
  rw [Pi.sub_apply,tail,if_neg hi,spike]
  split
  · subst i; exact (hr n).trans (le_add_of_nonneg_right (by positivity))
  · rename_i hn
    rw [sub_zero]
    refine (norm_le_insert (z i) ((r i : ℂ)*f i)).trans (add_le_add (hr _) ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (g.other _ hi hn) (hf _) (norm_nonneg _) hb

theorem Sol.energy (g : Gap r n b) (hu : Sol r b x u) :
    u 0 = x 0 + row x (tail u) 0 := by
  simpa only [g.zero,Complex.ofReal_one,tail_zero,mul_zero,sub_zero,one_mul] using hu.eq 0

theorem Sol.expansion (g : Gap r n b) (hu : Sol r b x u) :
    ‖u 0 - x 0 - x (-n) * ((r n : ℂ)*x n)‖ ≤ 7*b^3 := by
  have hb := g.pos
  have herr : Bdd (tail u - spike n ((r n : ℂ)*x n)) (6*b^2+b*b) := by
    apply g.residual (f:=x) hu.size.le (by positivity)
    intro i
    rw [hu.eq i,← mul_sub]
    refine (g.mul_le _ _).trans ?_
    rw [show x i + row x (tail u) i - u 0 * tail u i - x i =
      row x (tail u) i - u 0 * tail u i by ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    nlinarith [hu.size.row_le hu.cap.tail_le i,
      mul_le_mul (hu.cap 0) (hu.cap.tail_le i) (norm_nonneg _) (by positivity : 0 ≤ 2*b)]
  have hr := hu.size.row_le herr 0
  rw [row_sub_right hu.size hu.cap.tail_le (Bdd.spike_le n ((g.mul_le _ _).trans (hu.size.le n))),
    row_spike] at hr
  rw [hu.energy g,add_sub_cancel_left]
  exact hr.trans (by ring_nf; exact le_rfl)

end BlochApprox.Harmonics.Response

#print axioms BlochApprox.Harmonics.Response.Sol.expansion
