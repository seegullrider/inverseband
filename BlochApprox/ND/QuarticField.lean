import BlochApprox.ND.HarmonicRead

/-! Explicit convolution and translation derivative, with coefficients
read off by the mean and first Fourier coefficient. -/
open MeasureTheory Set Filter Real UnitAddTorus
open scoped Topology ENNReal ComplexConjugate

noncomputable section
namespace BlochApprox.ND.Quartic

local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

variable {f : X → ℝ} {α : ℝ}

def kernel (α : ℝ) := cosine (d := 1) (fun _ => 1) α

def profile (α m a b : ℝ) : Y :=
  ContinuousMap.const X m + α • (a • C₁ + b • S₁)

theorem profile_apply (α m a b : ℝ) (x : X) :
    profile α m a b x = m + α * (a * C₁ x + b * S₁ x) := rfl

theorem field_profile (hf : Box 1 f) (α : ℝ) :
    field (kernel α) f = profile α (∫ x, f x) (first f) (second f) := by
  ext x
  rw [field_apply hf.integrable,profile_apply]
  have hi : Integrable (fun y => f y * C₁ (x-y)) := int_mul_signal hf.integrable (test C₁ x)
  have e (y : X) : f y * kernel α (x-y) = f y + α * (f y * C₁ (x-y)) := by
    rw [kernel,cosine_apply]
    change f y * (1 + α * C₁ (x-y)) = _
    ring
  simp_rw [e]
  rw [integral_add hf.integrable (hi.const_mul _),integral_const_mul,projection hf]
  ring

def tangent (α a b : ℝ) := profile α 0 (2*π*b) (-(2*π*a))

theorem profile_partial (α m a b : ℝ) :
    Partial (profile α m a b) 0 (tangent α a b) := by
  intro x s
  have c (r : ℝ) : C₁ (x+pt r) = C₁ x * cos (2*π*r) - S₁ x * sin (2*π*r) := by
    rw [← c_pt,← s_pt]
    simp [C₁,S₁,wave_add,Complex.mul_re]
  have u (r : ℝ) : S₁ (x+pt r) = C₁ x * sin (2*π*r) + S₁ x * cos (2*π*r) := by
    rw [← c_pt,← s_pt]
    simp [C₁,S₁,wave_add,Complex.mul_im]
  have hd := (hasDerivAt_id' s).const_mul (2*π)
  have hc := (hd.cos.const_mul (C₁ x)).sub (hd.sin.const_mul (S₁ x))
  have hu := (hd.sin.const_mul (C₁ x)).add (hd.cos.const_mul (S₁ x))
  change HasDerivAt (fun t : ℝ => profile α m a b (x+pt t)) (tangent α a b (x+pt s)) s
  simp_rw [tangent,profile_apply,c,u]
  convert (((hc.const_mul a).add (hu.const_mul b)).const_mul α).const_add m using 1
  ring

theorem obs_const (v : Y) (c : ℝ) : obs v (ContinuousMap.const X c) = c * obs 1 v := by
  rw [show ContinuousMap.const X c = c • (1:Y) by ext; simp,map_smul,smul_eq_mul,obs_symm v]

@[simp] theorem avg_profile (α m a b : ℝ) : avg (profile α m a b) = m := by
  have h : obs 1 1 = 1 := by simp [obs_apply]
  simp [avg,profile,obs_const,ortho.1,ortho.2.1,h]

theorem read_cos (ha : α ≠ 0) (m a b : ℝ) : cosinePart α (profile α m a b) = a := by
  obtain ⟨h₁,_,h₂,h₃,_⟩ := ortho
  simp [cosinePart,profile,obs_const,h₁,h₂,h₃]
  field_simp
  ring

theorem read_sin (ha : α ≠ 0) (m a b : ℝ) : sinePart α (profile α m a b) = b := by
  obtain ⟨_,h₁,h₂,_,h₃⟩ := ortho
  simp [sinePart,profile,obs_const,h₁,obs_symm S₁ C₁,h₂,h₃]
  field_simp
  ring

end BlochApprox.ND.Quartic
