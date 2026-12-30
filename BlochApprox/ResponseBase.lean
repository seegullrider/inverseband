import BlochApprox.ManyBands

/-! Summable convolution rows on the infinite reciprocal lattice. Energy and potential are divided by the same positive scale d. -/

open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section
namespace BlochApprox.Harmonics.Response

local instance instResponseBasePositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instResponseBaseLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev Seq := Grid → ℂ

def mass {M : ℝ} (U : BoundedCellSource M) := ∫ x, M - U.value x ∂cellMeasure

def field (B : Momentum ≃L[ℝ] Momentum) (σ d : ℝ) {M : ℝ}
    (U : BoundedCellSource M) (i : Grid) : ℂ :=
  (gaussianWeight B (σ^2/2) (i 0,i 1) : ℂ) *
    cellCoeff (fun x => M - U.value x) (i 0,i 1) / (d:ℂ)

structure Size (x : Seq) (b : ℝ) : Prop where
  summable : Summable (fun i => ‖x i‖)
  bound : (∑' i, ‖x i‖) ≤ b

variable {x y u v : Seq} {a b c : ℝ}

theorem Size.le (hx : Size x a) (i : Grid) : ‖x i‖ ≤ a :=
  (hx.summable.le_tsum i (fun j _ => norm_nonneg (x j))).trans hx.bound

theorem Size.mono (hx : Size x a) (h : a ≤ b) : Size x b := ⟨hx.summable,hx.bound.trans h⟩

theorem Size.neg (hx : Size x a) : Size (-x) a := by
  constructor
  · simpa only [Pi.neg_apply,norm_neg] using hx.summable
  · simpa only [Pi.neg_apply,norm_neg] using hx.bound

theorem Size.add (hx : Size x a) (hy : Size y b) : Size (x + y) (a + b) := by
  have hm (i : Grid) : ‖(x + y) i‖ ≤ ‖x i‖ + ‖y i‖ := norm_add_le _ _
  have hs := hx.summable.add hy.summable
  have ht := hs.of_nonneg_of_le (fun i => norm_nonneg _) hm
  refine ⟨ht, (ht.tsum_le_tsum hm hs).trans ?_⟩
  rw [hx.summable.tsum_add hy.summable]
  exact add_le_add hx.bound hy.bound

def row (x u : Seq) (i : Grid) := ∑' j, x j * u (i-j)
def tail (u : Seq) (i : Grid) := if i = 0 then 0 else u i
def Bdd (u : Seq) (a : ℝ) : Prop := ∀ i, ‖u i‖ ≤ a

theorem Bdd.tail_le (hu : Bdd u a) : Bdd (tail u) a := by
  intro i
  unfold tail
  split
  · rw [norm_zero]; exact (norm_nonneg _).trans (hu i)
  · exact hu i

theorem Bdd.sub (hu : Bdd u a) (hv : Bdd v b) : Bdd (u-v) (a+b) :=
  fun i => (norm_sub_le _ _).trans (add_le_add (hu i) (hv i))

theorem Bdd.add (hu : Bdd u a) (hv : Bdd v b) : Bdd (u+v) (a+b) :=
  fun i => (norm_add_le _ _).trans (add_le_add (hu i) (hv i))

theorem Bdd.mono (hu : Bdd u a) (h : a ≤ b) : Bdd u b := fun i => (hu i).trans h

theorem Size.row_sum (hx : Size x a) (hu : Bdd u b) (i : Grid) :
    Summable (fun j => ‖x j * u (i-j)‖) :=
  (hx.summable.mul_right b).of_nonneg_of_le (fun j => norm_nonneg _) fun j => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hu _) (norm_nonneg _)

theorem Size.row_le (hx : Size x a) (hu : Bdd u b) : Bdd (row x u) (a*b) := by
  intro i
  have hb := (norm_nonneg _).trans (hu i)
  have hs := hx.row_sum hu i
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum
    (g := fun j => ‖x j‖ * b) (fun j => ?_) (hx.summable.mul_right b)).trans ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hu _) (norm_nonneg _)
  · rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right hx.bound hb

theorem row_add (hx : Size x a) (hy : Size y b) (hu : Bdd u c) (i : Grid) :
    row (x+y) u i = row x u i + row y u i := by
  unfold row
  simp only [Pi.add_apply, add_mul]
  exact (hx.row_sum hu i).of_norm.tsum_add (hy.row_sum hu i).of_norm

theorem row_sub_right (hx : Size x a) (hu : Bdd u b) (hv : Bdd v c) (i : Grid) :
    row x (u-v) i = row x u i - row x v i := by
  unfold row
  simp only [Pi.sub_apply,mul_sub]
  exact (hx.row_sum hu i).of_norm.tsum_sub (hx.row_sum hv i).of_norm

theorem row_add_right (hx : Size x a) (hu : Bdd u b) (hv : Bdd v c) (i : Grid) :
    row x (u+v) i = row x u i + row x v i := by
  unfold row
  simp only [Pi.add_apply,mul_add]
  exact (hx.row_sum hu i).of_norm.tsum_add (hx.row_sum hv i).of_norm

theorem row_neg (x u : Seq) (i : Grid) : row (-x) u i = -row x u i := by
  simp only [row,Pi.neg_apply,neg_mul,tsum_neg]

@[simp] theorem tail_zero (u : Seq) : tail u 0 = 0 := if_pos rfl

@[simp] theorem tail_sub (u v : Seq) : tail (u-v) = tail u - tail v := by
  funext i
  simp [tail]; split <;> simp

@[simp] theorem tail_add (u v : Seq) : tail (u+v) = tail u + tail v := by
  funext i
  simp [tail]; split <;> simp

end BlochApprox.Harmonics.Response

#print axioms BlochApprox.Harmonics.Response.Size.row_le
