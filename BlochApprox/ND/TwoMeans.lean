import BlochApprox.ND.WindowMean
import BlochApprox.ND.Bernstein

/-! Two ordinary averages of the lowest band already detect the obstruction.
The sets are compact, disjoint, and contained in the prescribed window. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

def pairError (B : BasisD d) (c : ℝ) (G : Signal d) (P Q : Set (Mom d)) (U V : ND.Cell d → ℝ) :=
  |firstAverage B c G P V - firstAverage B c G P U| +
  |firstAverage B c G Q V - firstAverage B c G Q U|

variable [NeZero d] (B : BasisD d) {G : Signal d}
    (hc : 0 < c) (hg : (∫ x, G x) = 1)

private theorem pair_ineq (x y : ℝ) : |x| + |2*y-2*x| ≤ 3 * (|x|+|y|) := by
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [abs_sub y x,abs_nonneg y]

include hc hg

theorem pair_control {P : Set (Mom d)} (hP : IsCompact P) (hp : 0 < volume P)
    {a : Mom d} (hd : Disjoint (moved P a) (moved P (-a)))
    (h₀ : P ⊆ zone B) (hw : moved P a ∪ moved P (-a) ⊆ zone B)
    {U V : ND.Cell d → ℝ} (hU : Admissible M U) (hV : Admissible M V) :
    let v := field G (fun x => M - V x)
    let u := field G (fun x => M - U x)
    |observe (patchProb P) B c (patchMap P) u - observe (patchProb P) B c (patchMap P) v| +
    |contrast (patchProb P) B (patchMap P) a c u - contrast (patchProb P) B (patchMap P) a c v| ≤
      3 * pairError B c G P (moved P a ∪ moved P (-a)) U V := by
  dsimp only
  have hm : moved P 0 = P := by simp [moved]
  have ht : translated (patchMap P) 0 = patchMap P := ContinuousMap.ext fun x => add_zero _
  have center := observation_diff hP B hc hg hp (show moved P 0 ⊆ zone B by rwa [hm]) hU hV
  rw [ht,hm] at center
  have l := observation_diff hP B hc hg hp (subset_union_left.trans hw) hU hV
  have r := observation_diff hP B hc hg hp (subset_union_right.trans hw) hU hV
  have side (W : ND.Cell d → ℝ) :
      firstAverage B c G (moved P a) W + firstAverage B c G (moved P (-a)) W =
        2 * firstAverage B c G (moved P a ∪ moved P (-a)) W :=
    wings_mean hP hd hw ((band_continuousOn B hc _ _).integrableOn_compact (zone_isCompact B))
  rw [center]
  unfold contrast difference
  refine le_trans (le_of_eq (congrArg (fun t : ℝ =>
    |firstAverage B c G P V - firstAverage B c G P U| + |t|) ?_)) (pair_ineq _ _)
  linarith only [center,l,r,side U,side V]

omit hc hg in
/-- The two sets depend only on the lattice and the window. The target can
then be chosen once for all slope budgets and all Fourier degrees. -/
theorem two_averages {O : Set (Mom d)} (hO : MeasurableSet O) (ho : O ⊆ zone B)
    (hp : 0 < volume O) :
    ∃ P ⊆ O, ∃ Q ⊆ O, IsCompact P ∧ IsCompact Q ∧ Disjoint P Q ∧ 0 < volume P ∧
    0 < volume Q ∧ ∀ {c M ε : ℝ} {G : Signal d} {G' : Fin d → Signal d},
    0 < c → 0 < M → 0 < ε → Smooth1 G G' → ¬Flat G → (∫ x, G x) = 1 →
    ∃ V : ND.Cell d → ℝ, Admissible M V ∧ 0 < (∫ x, M - V x) ∧ (∫ x, M - V x) < ε ∧
    ∃ a > 0, ∃ b > 0, ∀ U, Admissible M U →
      (∀ R : ℝ, 0 ≤ R → Slope U R → b / (1+R)^2 ≤ pairError B c G P Q U V) ∧
      (∀ p : ℕ, Cutoff p U → a / ((p:ℝ)+1)^2 ≤ pairError B c G P Q U V) := by
  obtain ⟨F,hfo,hF,hf,h⟩ := interior_sample B hO ho hp
  obtain ⟨P,t,hP,hp',ht,hk,hd,hd'⟩ := disjoint_patches B hF hf
  let Q := moved P t ∪ moved P (-t)
  have h₀ : P ⊆ O := fun k hk' => hfo (hk k hk').1
  have hw : Q ⊆ O := by
    rintro _ (⟨k,hk',rfl⟩ | ⟨k,hk',rfl⟩)
    · exact hfo (hk k hk').2.1
    · exact hfo (hk k hk').2.2
  have hq : 0 < volume Q := lt_of_lt_of_le (show 0 < volume (moved P t) by rwa [moved_volume])
    (measure_mono subset_union_left)
  refine ⟨P,h₀,Q,hw,hP,(moved_compact hP t).union (moved_compact hP (-t)),hd',hp',hq,?_⟩
  intro c M ε G G' hc hM hε hG hn hg
  letI : CompactSpace P := isCompact_iff_compactSpace.mp hP
  letI : IsProbabilityMeasure (patchProb P) := patch_probability hP hp'
  obtain ⟨δ,hδ,hsep⟩ := uniform_gap B hc hF h
  obtain ⟨g,hb,hm,hm',b,hb',gap⟩ := patch_obstruction (patchProb P) B (patchMap P) t
    (hfo.trans ho) hsep (fun x => hk x x.2) ht hδ hc hG hn hg (by positivity : 0 < 2*M) hε
  let V := fun x => M - g x
  have hV : Admissible M V := shift_cap hb
  have he : (fun x => M - V x) = g := by ext x; simp [V]
  have hl (U) (hU : Admissible M U) (R : ℝ) (hR : 0 ≤ R) (hu : Slope U R) :
      b/3 / (1+R)^2 ≤ pairError B c G P Q U V := by
    have e := pair_control B hc hg hP hp' hd (h₀.trans ho) (hw.trans ho) hU hV
    dsimp only at e
    rw [he] at e
    have le := (gap _ (shift_box hU) R hR (shift_slope hu)).trans
      (mul_le_mul_of_nonneg_right e (sq_nonneg _))
    rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    exact le.trans_eq (by unfold Q; ring)
  let K := 1 + 4 * Real.pi * M
  have hK : 0 < K := by unfold K; positivity
  refine ⟨V,hV,by rwa [he],by rwa [he],b/3 / K^2,by positivity,b/3,by positivity,
    fun U hU => ⟨hl U hU,fun p hu => ?_⟩⟩
  obtain ⟨W,hW,hs,hw'⟩ := cutoff_representative hU hu
  let L := 4 * Real.pi * M * ((p:ℝ)+1)
  have hL : 0 ≤ L := by unfold L; positivity
  have hle : 1+L ≤ K*((p:ℝ)+1) := by unfold L K; linarith [Nat.cast_nonneg (α := ℝ) p]
  have e : pairError B c G P Q W V = pairError B c G P Q U V := by
    simp only [pairError,firstAverage,hw']
  rw [← e,div_div,← mul_pow]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) hle 2)).trans (hl W hW L hL hs)

end BlochApprox.ND
