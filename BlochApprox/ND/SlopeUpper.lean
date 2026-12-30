import BlochApprox.ND.Upper
import BlochApprox.ND.FormComparison

/-! The same exponent for coordinate Lipschitz budgets, including R = 0. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

private theorem choose_degree {K R : ℝ} (hK : 0 < K) (hR : K ≤ R) :
    ∃ p : ℕ, K * ((p:ℝ)+1) ≤ R ∧ 1+R ≤ (1+K) * ((p:ℝ)+2) := by
  have h : 1 ≤ R/K := (one_le_div hK).mpr hR
  let n := ⌊R/K⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr h
  have hr : (n:ℝ) ≤ R/K := Nat.floor_le (by linarith)
  have hr' : R/K < (n:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hK] at hr
  rw [div_lt_iff₀ hK] at hr'
  refine ⟨n-1,?_⟩
  rw [Nat.cast_pred hn]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]

variable {G : Signal d}

private theorem slope_transfer [NeZero d] (B : BasisD d) (hc : 0 < c) (hM : 0 < M) (I : Set ℕ)
    (hu : ∃ A > 0, ∀ p : ℕ, ∀ V : ND.Cell d → ℝ, Admissible M V →
      ∃ U, Admissible M U ∧ Cutoff p U ∧ ∀ O ⊆ zone B, ∀ N ∈ I, 0 < N →
        rms B c G O U V N ≤ A / ((p:ℝ)+2)^2) :
    ∃ C > 0, ∀ R : ℝ, 0 ≤ R → ∀ V : ND.Cell d → ℝ, Admissible M V →
      ∃ U, Admissible M U ∧ Slope U R ∧ ∀ O ⊆ zone B, ∀ N ∈ I, 0 < N →
        rms B c G O U V N ≤ C / (1+R)^2 := by
  obtain ⟨A,hA,h⟩ := hu
  let K := 4 * Real.pi * M
  have hK : 0 < K := by unfold K; positivity
  let D := A + M * ‖G‖
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D*(1+K)^2,by positivity,fun R hR V hV => ?_⟩
  by_cases hr : K ≤ R
  · obtain ⟨p,hp,hp'⟩ := choose_degree hK hr
    obtain ⟨U,hU,hu,he⟩ := h p V hV
    obtain ⟨W,hW,hw,hw'⟩ := cutoff_representative hU hu
    refine ⟨W,hW,fun x i s => (hw x i s).trans
      (mul_le_mul_of_nonneg_right hp (abs_nonneg _)),fun O ho N hI hN => ?_⟩
    rw [show rms B c G O W V N = rms B c G O U V N by simp only [rms,errorSq,spectralError,hw']]
    refine (he O ho N hI hN).trans ((div_le_div_of_nonneg_right
      (show A ≤ D by unfold D; exact le_add_of_nonneg_right (by positivity)) (sq_nonneg _)).trans ?_)
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc D,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp' 2) hD.le
  have h0 : Admissible M (fun _ : ND.Cell d => 0) :=
    ⟨measurable_const,by intro x; simpa using hM.le⟩
  refine ⟨_,h0,by intro x i s; simp only [sub_self,norm_zero]; positivity,
    fun O ho N _ hN => (rms_le B G _ V hc ho hN).trans ?_⟩
  rw [field_constant,zero_mul,show ContinuousMap.const (ND.Cell d) (0:ℝ) = 0 by rfl,
    zero_sub,norm_neg]
  refine (smooth_bound hV G).trans ((show M * ‖G‖ ≤ D from le_add_of_nonneg_left hA.le).trans ?_)
  rw [le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) hD.le

theorem slope_upper [NeZero d] (B : BasisD d) (hc : 0 < c) (hM : 0 < M) (hG : PureC2 G) :
    ∃ C > 0, ∀ R : ℝ, 0 ≤ R → ∀ V : ND.Cell d → ℝ, Admissible M V →
      ∃ U, Admissible M U ∧ Slope U R ∧ ∀ O ⊆ zone B, ∀ N : ℕ, 0 < N →
        rms B c G O U V N ≤ C / (1+R)^2 := by
  simpa using slope_transfer B hc hM univ (G := G) (by simpa using fourier_upper B hc hM hG)

theorem first_order_slope_upper [NeZero d] (B : BasisD d) (hc : 0 < c) (hM : 0 < M)
    {G' : Fin d → Signal d} (hG : Smooth1 G G') {N : ℕ} (hN : 0 < N) :
    ∃ C > 0, ∀ R : ℝ, 0 ≤ R → ∀ V : ND.Cell d → ℝ, Admissible M V →
      ∃ U, Admissible M U ∧ Slope U R ∧ ∀ O ⊆ zone B,
        rms B c G O U V N ≤ C / (1+R)^2 := by
  simpa [hN] using slope_transfer B hc hM {N} (G := G) (by
    simpa [hN] using first_order_upper B hc hM hG hN)

end BlochApprox.ND
