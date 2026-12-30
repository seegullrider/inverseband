import BlochApprox.ND.Response
import BlochApprox.ND.Sample
import BlochApprox.ND.Difference

/-! Two scalar observations from the first band. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ]

theorem field_mean {G : Signal d} (hG : (∫ x, G x) = 1)
    {f : ND.Cell d → ℝ} (hf : Integrable f) : (∫ x, field G f x) = ∫ x, f x := by
  have hi := (continuous_test G).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  have he : (∫ x, test G x) = 1 := by
    ext y
    rw [ContinuousMap.integral_apply hi]
    exact (integral_sub_right_eq_self G y).trans hG
  change (∫ x, (WeakDual.toNormedDual (charge f)) (test G x)) = _
  rw [ContinuousLinearMap.integral_comp_comm _ hi,he]
  exact mass_eq hf

def translated (k : C(K,Mom d)) (a : Mom d) : C(K,Mom d) :=
  ⟨fun x => k x+a,k.continuous.add continuous_const⟩

variable (B : BasisD d) (k : C(K,Mom d)) (a : Mom d)

def contrast (c : ℝ) := difference (observe μ B c (translated k a))
  (observe μ B c (translated k (-a))) (observe μ B c k)

variable {F : Set (Mom d)} {δ : ℝ}
    (hz : F ⊆ zone B) (hsep : ∀ q ∈ F, Separated B c q δ)
    (hk : ∀ x, k x ∈ F ∧ k x+a ∈ F ∧ k x+(-a) ∈ F)
    (ha : ∀ j : GridD d, j ≠ 0 → ⟪freq B j,a⟫_ℝ ≠ 0)
    (hδ : 0 < δ)
include hsep hk ha hδ

theorem quadratic_mean (hc : 0 < c) (v : Signal d) (hv : ¬Flat v) :
    0 < (∫ x, quadratic B c hδ (k x+a) v ∂μ) + (∫ x, quadratic B c hδ (k x+ -a) v ∂μ)
      - 2 * (∫ x, quadratic B c hδ (k x) v ∂μ) := by
  have hi (l : C(K,Mom d)) : Integrable (fun x => quadratic B c hδ (l x) v) μ :=
    ((quadratic_continuous B c hδ v).comp l.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let f := fun x => quadratic B c hδ (k x + a) v
  let g := fun x => quadratic B c hδ (k x + -a) v
  let h := fun x => quadratic B c hδ (k x) v
  have hf : Integrable f μ := hi (translated k a)
  have hg : Integrable g μ := hi (translated k (-a))
  have hh : Integrable h μ := hi k
  have pos (x : K) : 0 < f x + g x - 2*h x := quadratic_strict B c hδ hc
    (hsep _ (hk x).2.1) (hsep _ (hk x).2.2) (hsep _ (hk x).1) ha v hv
  change 0 < (∫ x, f x ∂μ) + (∫ x, g x ∂μ) - 2 * (∫ x, h x ∂μ)
  rw [← integral_add hf hg,← integral_const_mul,← integral_sub (f := fun x => f x + g x) (hf.add hg) (hh.const_mul 2)]
  refine (integral_pos_iff_support_of_nonneg (f := fun x => f x + g x - 2 * h x) (fun x => (pos x).le)
    ((hf.add hg).sub (hh.const_mul 2))).mpr ?_
  have hu : Function.support (fun x => f x + g x - 2 * h x) = univ :=
    Set.eq_univ_of_forall (fun x => (pos x).ne')
  rw [hu,measure_univ]
  exact one_pos

include hz

theorem contrast_data [NeZero d] (hc : 0 < c) :
    Continuous (contrast μ B k a c) ∧ ContDiffAt ℝ 2 (contrast μ B k a c) 0 ∧
    contrast μ B k a c 0 = 0 ∧ fderiv ℝ (contrast μ B k a c) 0 = 0 ∧
    ∀ v, (Flat v → bend (contrast μ B k a c) 0 v = 0) ∧
      (¬Flat v → 0 < bend (contrast μ B k a c) 0 v) := by
  have h₁ : ∀ x, translated k a x ∈ zone B := fun x => hz (hk x).2.1
  have h₂ : ∀ x, translated k (-a) x ∈ zone B := fun x => hz (hk x).2.2
  have h₀ : ∀ x, k x ∈ zone B := fun x => hz (hk x).1
  obtain ⟨hf,ef,df,qf⟩ := observe_smooth μ B (translated k a) hδ hc h₁
    (fun x => hsep _ (hk x).2.1)
  obtain ⟨hg,eg,dg,qg⟩ := observe_smooth μ B (translated k (-a)) hδ hc h₂
    (fun x => hsep _ (hk x).2.2)
  obtain ⟨hh,eh,dh,qh⟩ := observe_smooth μ B k hδ hc h₀ (fun x => hsep _ (hk x).1)
  have cf := observe_continuous μ B _ hc h₁
  have cg := observe_continuous μ B _ hc h₂
  have ch := observe_continuous μ B _ hc h₀
  obtain ⟨hd,hd',he⟩ := difference_smooth hf hg hh (df.trans dh.symm) (dg.trans dh.symm)
  refine ⟨(cf.sub ch).sub (ch.sub cg),hd,by simp [contrast,difference,ef,eg,eh],hd',fun v => ?_⟩
  rw [contrast,he,qf,qg,qh]
  constructor
  · rintro ⟨r,rfl⟩
    simp [quadratic_constant]
  intro hv
  have hp := quadratic_mean μ B k a hsep hk ha hδ hc v hv
  simp only [translated,ContinuousMap.coe_mk]
  linarith only [hp]

/-- The target is fixed before the candidate and slope budget are chosen. -/
theorem patch_obstruction [NeZero d] (hc : 0 < c) {G : Signal d} {G' : Fin d → Signal d}
    (hG : Smooth1 G G') (hn : ¬Flat G) (hg : (∫ x, G x) = 1) {H ε : ℝ} (hH : 0 < H) (hε : 0 < ε) :
    ∃ g, Box H g ∧ 0 < (∫ x, g x) ∧ (∫ x, g x) < ε ∧
    ∃ b > 0, ∀ f, Box H f → ∀ L : ℝ, 0 ≤ L → Slope f L →
      b ≤ (|observe μ B c k (field G f) - observe μ B c k (field G g)| +
        |contrast μ B k a c (field G f) - contrast μ B k a c (field G g)|) * (1+L)^2 := by
  have h₀ : ∀ x, k x ∈ zone B := fun x => hz (hk x).1
  obtain ⟨hs,he,hd,_⟩ := observe_smooth μ B k hδ hc h₀ (fun x => hsep _ (hk x).1)
  obtain ⟨ct,hs',he',hd',q⟩ := contrast_data μ B k a hz hsep hk ha hδ hc
  refine convolution_obstruction hH hG _ _ (observe_continuous μ B k hc h₀).continuousOn
    ct.continuousOn hs hs' he he' hd' (fun w => by rw [hd,meanL_apply]) ?_ ?_ ?_ ?_ ?_ hε
  · intro f hf
    have hm := observe_mean μ B k hc h₀ (field G f)
    rwa [field_mean hg hf.integrable] at hm
  · intro w
    by_cases h : Flat w
    · exact ((q w).1 h).ge
    · exact ((q w).2 h).le
  · intro w hw t
    have hf : Flat w := Classical.byContradiction fun hn => ((q w).2 hn).ne' hw
    obtain ⟨r,rfl⟩ := hf
    exact (q _).1 ⟨r,rfl⟩
  · exact fun r => (q _).1 ⟨r,rfl⟩
  · obtain ⟨f,hf,hf'⟩ := nonconstant_sample hn hH
    exact ⟨f,hf,(q _).2 hf'⟩

end BlochApprox.ND
