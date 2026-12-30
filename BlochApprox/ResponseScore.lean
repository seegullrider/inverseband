import BlochApprox.ResponseBase

/-! Quantitative choice of scale and gain under a pair of admissible changes to the source. -/

open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section
namespace BlochApprox.Harmonics.Response

local instance instResponseScorePositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instResponseScoreLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The central average controls the source mass. The exterior average
detects the selected harmonic. Both arguments are in scaled energy units. -/
def score (G t A S : ℝ) := t*(S-A) - 4*G*(A-t)^2

structure Scale (G t b z : ℝ) : Prop where
  big : 1 ≤ G
  time : 0 < t
  link : b = 4*G*t
  small : b ≤ 1/32
  pos : 0 < z
  budget : (300+4*G*(256+16000*G))*b^3 ≤ z^2/2

variable {G t b z : ℝ}

theorem choose_scale (hG : 1 ≤ G) {a : ℝ} (ha : 0 < a) :
    ∃ t : ℝ, Scale G t (4*G*t) (a*t/4) := by
  have hg : 0 < G := by linarith
  let K := (300+4*G*(256+16000*G))*(4*G)^3
  have hk : 0 < K := by dsimp [K]; positivity
  let t := min ((1/32)/(4*G)) ((a^2/32)/K)
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨t,hG,ht,rfl,(le_div_iff₀' (by positivity)).mp (min_le_left _ _),by positivity,?_⟩
  have h : K*t ≤ a^2/32 := (le_div_iff₀' hk).mp (min_le_right _ _)
  calc
    _ = K*t*t^2 := by dsimp [K]; ring
    _ ≤ a^2/32*t^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = _ := by ring

namespace Scale

theorem gp (q : Scale G t b z) : 0 < G := by linarith [q.big]
theorem bp (q : Scale G t b z) : 0 < b := by
  rw [q.link]; exact mul_pos (mul_pos (by norm_num) q.gp) q.time

theorem budget' (q : Scale G t b z) :
    300*(t*b^3) + 4*G*(256*t*b^3+4000*b^4) ≤ t*z^2/2 := by
  have h := mul_le_mul_of_nonneg_left q.budget q.time.le
  have g := q.gp
  have p := q.time
  rw [q.link] at h ⊢
  linarith

theorem mass_cap (q : Scale G t b z) {A S m : ℝ}
    (hl : 0 ≤ m) (hm : m ≤ A) (hs : S ≤ G*m) (hf : 0 ≤ score G t A S) :
    A ≤ 2*t := by
  have hA := hl.trans hm
  have hg := q.gp
  have ht := q.time
  by_contra! hh
  have hsq : t*A < 4*(A-t)^2 := by nlinarith [mul_pos (by linarith : 0 < A-2*t) ht]
  have h1 := mul_lt_mul_of_pos_left hsq hg
  have h2 := mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left hm hg.le)) ht.le
  unfold score at hf
  nlinarith [mul_nonneg ht.le hA]

theorem witness (q : Scale G t b z) {A S X : ℝ}
    (ha : |A-t| ≤ 8*b^3) (hs : X^2/2-7*b^3 ≤ S-t) (hx : 4*z ≤ X) :
    4*t*z^2 ≤ score G t A S := by
  have ht := q.time
  have hg := q.gp
  have hb := q.bp
  have hz := q.pos
  have hw : (A-t)^2 ≤ 64*b^4 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at h1
    have h2 : b^2 ≤ 1 := pow_le_one₀ hb.le (by linarith [q.small])
    linarith [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ b^4)]
  have lower : 8*z^2 - 15*b^3 ≤ S-A := by
    nlinarith [(abs_le.mp ha).2,pow_le_pow_left₀ (by positivity) hx 2]
  unfold score
  linarith [q.budget', mul_le_mul_of_nonneg_left lower ht.le,
    mul_le_mul_of_nonneg_left hw hg.le,show 0 ≤ G*t*b^3 by positivity,
    show 0 ≤ G*b^4 by positivity,show 0 ≤ t*z^2 by positivity,show 0 ≤ t*b^3 by positivity]

theorem detect (q : Scale G t b z) {A S X m : ℝ}
    (ha : |A-m| ≤ 8*b^3) (hs : S-m ≤ X^2+7*b^3)
    (hf : 2*t*z^2 ≤ score G t A S) (hx : 0 ≤ X) : z ≤ X := by
  have hg := q.gp
  have ht := q.time
  have hb := q.bp
  have hz := q.pos
  have hu : S-A ≤ X^2+15*b^3 := by linarith [(abs_le.mp ha).1]
  by_contra! h
  unfold score at hf
  linarith [q.budget',mul_le_mul_of_nonneg_left hu ht.le,
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h hx (by decide : (2:ℕ) ≠ 0)) ht,
    show 0 ≤ G*(A-t)^2 by positivity, show 0 ≤ G*t*b^3 by positivity,
    show 0 ≤ G*b^4 by positivity, show 0 ≤ t*z^2 by positivity,show 0 ≤ t*b^3 by positivity]

theorem improve (q : Scale G t b z) {A S Av Sv Aw Sw Y s : ℝ}
    (hs : 0 ≤ s) (hA : 0 ≤ A) (hA' : A ≤ 2*t)
    (hv : |Av-A| ≤ 22*b^2*s) (hw : |Aw-A| ≤ 22*b^2*s)
    (ha : |(Av-A)+(Aw-A)| ≤ 128*b^3*s^2)
    (he : Y^2 - 126*b^3*s^2 ≤ (Sv-S)+(Sw-S)) (hy : z*s ≤ Y) :
    score G t A S + t*z^2*s^2/4 ≤ score G t Av Sv ∨
    score G t A S + t*z^2*s^2/4 ≤ score G t Aw Sw := by
  have hg := q.gp
  have ht := q.time
  have hb := q.bp
  have hz := q.pos
  have hp : (Av-t)^2+(Aw-t)^2-2*(A-t)^2 ≤ (256*t*b^3+4000*b^4)*s^2 := by
    have h : |(A-t)*((Av-A)+(Aw-A))| ≤ t*(128*b^3*s^2) := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr (by constructor <;> linarith)) ha (abs_nonneg _) ht.le
    have hv' := pow_le_pow_left₀ (abs_nonneg _) hv 2
    have hw' := pow_le_pow_left₀ (abs_nonneg _) hw 2
    rw [sq_abs] at hv' hw'
    linarith [(abs_le.mp h).2,show 0 ≤ b^4*s^2 by positivity]
  have hd : z^2*s^2-254*b^3*s^2 ≤ (Sv-Av)+(Sw-Aw)-2*(S-A) := by
    linarith [(abs_le.mp ha).2,pow_le_pow_left₀ (by positivity) hy 2]
  unfold score
  by_contra! hh
  linarith [hh.1,hh.2,mul_le_mul_of_nonneg_right q.budget' (sq_nonneg s),
    mul_le_mul_of_nonneg_left hp hg.le,mul_le_mul_of_nonneg_left hd ht.le,
    show 0 ≤ t*b^3*s^2 by positivity]

end Scale
end BlochApprox.Harmonics.Response

#print axioms BlochApprox.Harmonics.Response.choose_scale
#print axioms BlochApprox.Harmonics.Response.Scale.improve
