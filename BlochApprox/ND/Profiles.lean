import BlochApprox.ND.Optimization
import BlochApprox.ND.SlopeLaw
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Embed the first N ordered bands into a Hilbert space with exactly
the normalization of `rms`. The volume measure is restricted to O. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

local instance profile_two : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩

abbrev Profile (O : Set (Mom d)) (N : ℕ) :=
  PiLp 2 (fun _ : Fin N => Lp ℝ 2 (volume.restrict O))

variable [NeZero d] (B : BasisD d) {O : Set (Mom d)} (hc : 0 < c) (ho : O ⊆ zone B)
    (N : ℕ) (G : Signal d)

include hc ho in
theorem band_mem (v : Signal d) (n : ℕ) :
    MemLp (fun k => band B c k v n) 2 (volume.restrict O) := by
  apply MemLp.mono_measure (Measure.restrict_mono_set volume ho)
  have h := band_continuousOn B hc v n
  have hi := h.integrableOn_compact (μ := volume) (zone_isCompact B)
  exact (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr
    ((h.pow 2).integrableOn_compact (zone_isCompact B))

def bands (v : Signal d) : Profile O N :=
  (WithLp.equiv 2 (Fin N → Lp ℝ 2 (volume.restrict O))).symm
    (fun i => (band_mem B hc ho v i).toLp _)

def profile (v : Signal d) : Profile O N :=
  (Real.sqrt N * Real.sqrt (volume.real (zone B)))⁻¹ • bands B hc ho N v

def point (U : ND.Cell d → ℝ) := profile B hc ho N (field G U)

def full (M : ℝ) := point B hc ho N G '' {V | Admissible M V}

def limited (M : ℝ) (p : ℕ) :=
  point B hc ho N G '' {U | Admissible M U ∧ Cutoff p U}

theorem dist_eq_rms (U V : ND.Cell d → ℝ) :
    dist (point B hc ho N G U) (point B hc ho N G V) = rms B c G O U V N := by
  rw [point,point,profile,profile,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),rms_formula,div_eq_inv_mul,PiLp.norm_eq_of_L2]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  let f := (band_mem B hc ho (field G U) i).toLp _
  let g := (band_mem B hc ho (field G V) i).toLp _
  change ‖f - g‖^2 = _
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f g,(band_mem B hc ho (field G U) i).coeFn_toLp,
    (band_mem B hc ho (field G V) i).coeFn_toLp] with k hs hf hg
  change f k = _ at hf
  change g k = _ at hg
  rw [hs,Pi.sub_apply,hf,hg]
  simp [spectralError,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,pow_two]

theorem profiles_continuous {S : Set (ND.Cell d → ℝ)} (hN : 0 < N) :
    ContinuousOn (profile B hc ho N) (field G '' S) := by
  apply LipschitzOnWith.continuousOn (K := 1)
  apply LipschitzOnWith.of_dist_le_mul
  rintro _ ⟨U,_,rfl⟩ _ ⟨V,_,rfl⟩
  rw [NNReal.coe_one,one_mul,dist_eq_norm (field G U)]
  exact (dist_eq_rms B hc ho N G U V).trans_le (rms_le B G U V hc ho hN)

end BlochApprox.ND
