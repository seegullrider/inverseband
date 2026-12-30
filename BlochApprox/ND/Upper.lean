import BlochApprox.ND.Jackson
import BlochApprox.ND.BandDistance

/-! One positive approximation of each source controls every band, independent
of the lattice, the kinetic coefficient and the observation window. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

open SineKernel

variable {G : Signal d}

/-- A single constant for all lattices, all positive kinetic coefficients,
all bands and all targets. No mass or sign condition on G is needed. -/
theorem field_upper (hM : 0 < M) (hG : PureC2 G) :
    ∃ C > 0, ∀ p : ℕ, ∀ V : ND.Cell d → ℝ, Admissible M V →
      ∃ U, Admissible M U ∧ Cutoff p U ∧ ‖field G U - field G V‖ ≤ C / ((p:ℝ)+2)^2 := by
  obtain ⟨A,hA,h⟩ := jackson hG
  refine ⟨M*A*Real.pi^2/2+1,by positivity,fun p V hV =>
    ⟨field (tensor d p) V,field_admissible hV (tensor_nonneg p) (tensor_normalized d p),
      field_cutoff hV (tensor_cutoff d p),?_⟩⟩
  refine (field_error hV G _).trans ((mul_le_mul_of_nonneg_left (h p) hM.le).trans ?_)
  rw [show M * (A * factor p) = (M*A*Real.pi^2/2)/((p:ℝ)+2)^2 by unfold factor; field_simp; ring]
  exact div_le_div_of_nonneg_right (lt_add_one _).le (sq_nonneg _)

theorem fourier_upper [NeZero d] (B : BasisD d) (hc : 0 < c) (hM : 0 < M) (hG : PureC2 G) :
    ∃ C > 0, ∀ p : ℕ, ∀ V : ND.Cell d → ℝ, Admissible M V →
      ∃ U, Admissible M U ∧ Cutoff p U ∧ ∀ O ⊆ zone B, ∀ N : ℕ, 0 < N →
        rms B c G O U V N ≤ C / ((p:ℝ)+2)^2 := by
  obtain ⟨C,hC,h⟩ := field_upper hM hG
  refine ⟨C,hC,fun p V hV => ?_⟩
  obtain ⟨U,hu,hp,hb⟩ := h p V hV
  exact ⟨U,hu,hp,fun O ho _ hN => (rms_le B G U V hc ho hN).trans hb⟩

end BlochApprox.ND
