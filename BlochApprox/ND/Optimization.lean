import BlochApprox.ND.BandDistance
import BlochApprox.ND.Cutoff

/-! Global reoptimization over an arbitrary competitor class. Both the best
fit and the worst case use genuine real infima and suprema. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

variable (B : BasisD d) (c : ℝ) (G : Signal d) (M : ℝ)
    (O : Set (Mom d)) (N : ℕ) (S : (ND.Cell d → ℝ) → Prop)

/-- Best error for one attainable target V. -/
def fit (V : ND.Cell d → ℝ) :=
  sInf ((fun U => rms B c G O U V N) '' {U | Admissible M U ∧ S U})

/-- Worst best error over all bounded targets. -/
def radius := sSup (fit B c G M O N S '' {V | Admissible M V})

def best (V : ND.Cell d → ℝ) (p : ℕ) := fit B c G M O N (Cutoff p) V

def worst (p : ℕ) := radius B c G M O N (Cutoff p)

variable {c G M O N S} {V U : ND.Cell d → ℝ}

theorem fit_le (hU : Admissible M U) (hs : S U) :
    fit B c G M O N S V ≤ rms B c G O U V N := by
  apply csInf_le _ (mem_image_of_mem _ (show U ∈ {U | Admissible M U ∧ S U} from ⟨hU,hs⟩))
  exact ⟨0,by rintro _ ⟨W,_,rfl⟩; exact Real.sqrt_nonneg _⟩

theorem le_fit {l : ℝ} (hne : ∃ U, Admissible M U ∧ S U)
    (h : ∀ U, Admissible M U → S U → l ≤ rms B c G O U V N) :
    l ≤ fit B c G M O N S V := by
  refine le_csInf (Nonempty.image _ hne) ?_
  rintro _ ⟨U,⟨hU,hs⟩,rfl⟩
  exact h U hU hs

variable [NeZero d]

theorem rms_mono (hc : 0 < c) (ho : O ⊆ zone B) :
    rms B c G O U V N ≤ rms B c G (zone B) U V N := by
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum (fun n _ => ?_)
  have hint : IntegrableOn (fun k => (spectralError B c G U V n k)^2) (zone B) volume :=
    (((band_continuousOn B hc (field G U) n).sub
      (band_continuousOn B hc (field G V) n)).pow 2).integrableOn_compact (zone_isCompact B)
  exact setIntegral_mono_set hint (ae_of_all _ (fun _ => sq_nonneg _)) (ae_of_all _ ho)

theorem optimize (hc : 0 < c) (ho : O ⊆ zone B) (hV : Admissible M V)
    {l u : ℝ} (hl : ∀ U, Admissible M U → S U → l ≤ rms B c G O U V N)
    (hu : ∀ W, Admissible M W → ∃ U, Admissible M U ∧ S U ∧ rms B c G (zone B) U W N ≤ u) :
    l ≤ fit B c G M O N S V ∧
    fit B c G M O N S V ≤ radius B c G M O N S ∧
    radius B c G M O N S ≤ radius B c G M (zone B) N S ∧
    radius B c G M (zone B) N S ≤ u := by
  obtain ⟨U,hU,hS,_⟩ := hu V hV
  have hne : ∃ U, Admissible M U ∧ S U := ⟨U,hU,hS⟩
  have h₁ (W : ND.Cell d → ℝ) : fit B c G M O N S W ≤ fit B c G M (zone B) N S W :=
    le_fit B hne (fun _ h hs => (fit_le B h hs).trans (rms_mono B hc ho))
  have h₂ (W) (hW : Admissible M W) : fit B c G M (zone B) N S W ≤ u := by
    obtain ⟨Z,hZ,hz,h⟩ := hu W hW
    exact (fit_le B hZ hz).trans h
  have hb : BddAbove (fit B c G M (zone B) N S '' {W | Admissible M W}) :=
    ⟨u,by rintro _ ⟨W,hW,rfl⟩; exact h₂ W hW⟩
  have hb' : BddAbove (fit B c G M O N S '' {W | Admissible M W}) :=
    ⟨u,by rintro _ ⟨W,hW,rfl⟩; exact (h₁ W).trans (h₂ W hW)⟩
  have hn : Set.Nonempty {W | Admissible M W} := ⟨V,hV⟩
  refine ⟨le_fit B hne hl,le_csSup hb' ⟨V,hV,rfl⟩,csSup_le (hn.image _) ?_,
    csSup_le (hn.image _) ?_⟩
  · rintro _ ⟨W,hW,rfl⟩
    exact (h₁ W).trans (le_csSup hb ⟨W,hW,rfl⟩)
  · rintro _ ⟨W,hW,rfl⟩
    exact h₂ W hW

end BlochApprox.ND
