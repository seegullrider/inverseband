import BlochApprox.ND.BandDistance

/-! From explicit quadratic bounds to a two-sided asymptotic and its limit. -/

open Asymptotics Filter
open scoped Topology

noncomputable section
namespace BlochApprox.ND

theorem quadratic_rate {ι : Type*} {l : Filter ι} {x f : ι → ℝ}
    (hx : Tendsto x l atTop) {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (h : ∀ i, 0 ≤ x i → a / (1+x i)^2 ≤ f i ∧ f i ≤ C / (1+x i)^2) :
    IsTheta l f (fun i => 1 / (x i)^2) ∧ Tendsto f l (𝓝 0) := by
  have ht : IsTheta l f (fun i => 1 / (x i)^2) := by
    constructor
    · refine isBigO_iff.mpr ⟨C,?_⟩
      filter_upwards [hx.eventually (eventually_ge_atTop 1)] with i hi
      have hn : 1 ≤ x i := hi
      obtain ⟨h₁,h₂⟩ := h i (by linarith)
      have hp : 0 ≤ f i := le_trans (by positivity) h₁
      rw [Real.norm_of_nonneg hp,Real.norm_of_nonneg (by positivity),← mul_div_assoc,mul_one]
      exact h₂.trans (div_le_div_of_nonneg_left hC.le (by positivity) (by nlinarith))
    · refine isBigO_iff.mpr ⟨4/a,?_⟩
      filter_upwards [hx.eventually (eventually_ge_atTop 1)] with i hi
      have hn : 1 ≤ x i := hi
      have h₁ := (h i (by linarith)).1
      have hp : 0 ≤ f i := le_trans (by positivity) h₁
      rw [Real.norm_of_nonneg hp,Real.norm_of_nonneg (by positivity)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4/a))
      have he : (1+x i)^2 ≤ 4*(x i)^2 := by nlinarith
      rw [← mul_div_assoc,div_mul_cancel₀ _ ha.ne']
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  exact ⟨ht,ht.isBigO.trans_tendsto (tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hx))⟩

end BlochApprox.ND
