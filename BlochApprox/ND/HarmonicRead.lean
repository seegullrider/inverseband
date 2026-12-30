import BlochApprox.ND.Moment

/-! Mean and first sine and cosine moments on the full space of fields. -/
open MeasureTheory Set Filter Real UnitAddTorus
open scoped Topology ENNReal ComplexConjugate

noncomputable section
namespace BlochApprox.ND.Quartic

local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

def obs (v : Y) : Y →L[ℝ] ℝ := WeakDual.toNormedDual (charge v)

theorem obs_apply (v u : Y) : obs v u = ∫ x, v x * u x :=
  charge_apply (v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) u

theorem obs_symm (v u : Y) : obs v u = obs u v := by
  rw [obs_apply,obs_apply]; simp_rw [mul_comm (v _)]

theorem obs_shift (v u : Y) (a : X) :
    obs (shift a v) (shift a u) = obs v u := by
  rw [obs_apply,obs_apply]
  exact integral_add_right_eq_self (fun y => v y * u y) a

theorem c_add (x y : X) : C₁ (x+y) = C₁ x * C₁ y - S₁ x * S₁ y := by
  simp [C₁,S₁,wave_add,Complex.mul_re]

theorem s_add (x y : X) : S₁ (x+y) = C₁ x * S₁ y + S₁ x * C₁ y := by
  simp [C₁,S₁,wave_add,Complex.mul_im]

theorem unit (x : X) : C₁ x ^ 2 + S₁ x ^ 2 = 1 := by
  have e : ‖wave x‖ = 1 := by simp [wave,mFourier,norm_prod,fourier_apply]
  simpa [C₁,S₁,e,Complex.normSq_apply,sq] using Complex.normSq_eq_norm_sq (wave x)

theorem ortho : obs 1 C₁ = 0 ∧ obs 1 S₁ = 0 ∧ obs C₁ S₁ = 0 ∧
    obs C₁ C₁ = 1/2 ∧ obs S₁ S₁ = 1/2 := by
  let a := pt (1/4)
  have hc : shift a C₁ = -S₁ := by
    ext x
    rw [shift_apply,c_add]
    simp only [a,c_pt,s_pt,show 2*π*(1/4)=π/2 by ring,cos_pi_div_two,sin_pi_div_two]
    simp
  have hs : shift a S₁ = C₁ := by
    ext x
    rw [shift_apply,s_add]
    simp only [a,c_pt,s_pt,show 2*π*(1/4)=π/2 by ring,cos_pi_div_two,sin_pi_div_two]
    simp
  have h₀ := obs_shift 1 C₁ a
  have h₁ := obs_shift 1 S₁ a
  have h₂ := obs_shift S₁ C₁ a
  have h₃ := obs_shift S₁ S₁ a
  have ho : shift a 1 = 1 := rfl
  rw [ho,hc,map_neg] at h₀
  rw [ho,hs] at h₁
  rw [hs,hc,map_neg,obs_symm S₁] at h₂
  rw [hs] at h₃
  have he : obs C₁ C₁ + obs S₁ S₁ = 1 := by
    have hi (v : Y) := int_mul_signal
      (v.continuous.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)) v
    rw [obs_apply,obs_apply,← integral_add (hi C₁) (hi S₁)]
    simp_rw [← sq,unit]
    simp
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

def avg := obs 1
def cosinePart (α : ℝ) := (2/α) • obs C₁
def sinePart (α : ℝ) := (2/α) • obs S₁

theorem mean_eq (v : Y) : avg v = ∫ x, v x := by simp [avg,obs_apply]

theorem avg_bound (v : Y) : |avg v| ≤ ‖v‖ := by
  rw [mean_eq]
  exact (norm_integral_le_integral_norm (μ := volume) (fun x => v x)).trans (by
    simpa using integral_mono
      (v.continuous.norm.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _))
      (integrable_const _) v.norm_coe_le_norm)

end BlochApprox.ND.Quartic
