import BlochApprox.ResponseJump

/-! Real spectral estimates for the central and near-resonant observations. -/

open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section
namespace BlochApprox.Harmonics.Response

local instance instResponseRealPositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instResponseRealLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {b s : ℝ} {x h u v w : Seq} {n : Grid} {r : Grid → ℝ}

theorem hermitian_mul (q : ℝ) (z : ℂ) :
    conj z * ((q : ℂ)*z) = ((q*‖z‖^2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul,Complex.sq_norm,← Complex.mul_conj]
  ring

theorem expansion_real (g : Gap r n b) (hu : Sol r b x u)
    (hx : x (-n) = conj (x n)) {e m : ℝ} (he : u 0 = e) (hm : x 0 = m) :
    |e-m-r n*‖x n‖^2| ≤ 7*b^3 := by
  have h₁ := hu.expansion g
  rw [hx,hermitian_mul,he,hm,← Complex.ofReal_sub,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at h₁
  exact h₁

theorem jump_real (g : Gap r n b) (hu : Sol r b x u) (hv : Sol r b (x+h) v)
    (hs : 0 ≤ s) (hh : Size h (b*s)) (hz : h 0 = 0)
    {e f : ℝ} (he : u 0 = e) (hf : v 0 = f) : |f-e| ≤ 22*b^2*s := by
  have h₁ := (jump g hu hv hs hh).2 0
  rw [Pi.sub_apply,hz,mul_zero,sub_zero,he,hf,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at h₁
  exact h₁

theorem pair_real (g : Gap r n b) (hu : Sol r b x u) (hv : Sol r b (x+h) v)
    (hw : Sol r b (x+ -h) w) (hs : 0 ≤ s) (hh : Size h (b*s))
    (hn : h (-n) = conj (h n)) {e f l : ℝ}
    (he : u 0 = e) (hf : v 0 = f) (hl : w 0 = l) :
    |(f-e)+(l-e)-2*(r n*‖h n‖^2)| ≤ 126*b^3*s^2 := by
  have h₁ := pair_expansion g hu hv hw hs hh
  rw [hn,hermitian_mul,he,hf,hl, ← Complex.ofReal_ofNat,← Complex.ofReal_mul,
    ← Complex.ofReal_sub,← Complex.ofReal_sub,← Complex.ofReal_add,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at h₁
  exact h₁

theorem local_expansion (g : Gap r n b) (hu : Sol r b x u)
    (hx : x (-n) = conj (x n)) {e m : ℝ} (he : u 0 = e) (hm : x 0 = m) :
    (|r n| ≤ b → |e-m| ≤ 8*b^3) ∧
    (1/2 ≤ r n → ‖x n‖^2 / 2 - 7*b^3 ≤ e-m ∧ e-m ≤ ‖x n‖^2 + 7*b^3) := by
  have hr := abs_le.mp (expansion_real g hu hx he hm)
  have hb := g.pos
  constructor
  · intro hs
    have hle : |r n * ‖x n‖^2| ≤ b*b^2 := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg ‖x n‖)]
      exact mul_le_mul hs (pow_le_pow_left₀ (norm_nonneg _) (hu.size.le _) _) (sq_nonneg _) hb
    rw [abs_le] at hle ⊢
    constructor <;> linarith
  · intro hn
    have hl := mul_le_mul_of_nonneg_right hn (sq_nonneg ‖x n‖)
    have hh := mul_le_mul_of_nonneg_right (abs_le.mp (g.unit n)).2 (sq_nonneg ‖x n‖)
    constructor <;> linarith

theorem local_pair (g : Gap r n b) (hu : Sol r b x u) (hv : Sol r b (x+h) v)
    (hw : Sol r b (x+ -h) w) (hs : 0 ≤ s) (hh : Size h (b*s))
    (hn : h (-n) = conj (h n)) {e f l : ℝ}
    (he : u 0 = e) (hf : v 0 = f) (hl : w 0 = l) :
    (|r n| ≤ b → |(f-e)+(l-e)| ≤ 128*b^3*s^2) ∧
    (1/2 ≤ r n → ‖h n‖^2 - 126*b^3*s^2 ≤ (f-e)+(l-e)) := by
  have hr := abs_le.mp (pair_real g hu hv hw hs hh hn he hf hl)
  have hb := g.pos
  constructor
  · intro ht
    have hle : |r n * ‖h n‖^2| ≤ b*(b*s)^2 := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg ‖h n‖)]
      exact mul_le_mul ht (pow_le_pow_left₀ (norm_nonneg _) (hh.le _) _) (sq_nonneg _) hb
    rw [abs_le] at hle ⊢
    constructor <;> linarith
  · intro ht
    linarith [mul_le_mul_of_nonneg_right ht (sq_nonneg ‖h n‖)]

end BlochApprox.Harmonics.Response

#print axioms BlochApprox.Harmonics.Response.local_expansion
#print axioms BlochApprox.Harmonics.Response.local_pair
