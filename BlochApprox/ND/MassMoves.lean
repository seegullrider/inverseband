import BlochApprox.ND.RoughField

/-! Both comparison sources preserve the integral, even for rough kernels. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators

noncomputable section
namespace BlochApprox.ND
variable {d : ℕ} {H : ℝ}
local instance : Fact (1 ≤ (1:ℝ≥0∞)) := ⟨le_rfl⟩

def sliceBox (d : ℕ) (H : ℝ) (P : Set ℝ) : Set (Cell d → ℝ) :=
  {f | Box H f ∧ (∫ x, f x) ∈ P}

theorem source_slice (hH : 0 ≤ H) (P : Set ℝ) :
    source '' sliceBox d H P =
    sourceBall (Kernel d) H ∩ (restrictInput ⁻¹' inputs d H ∩
      (fun V => mass (restrictInput V)) ⁻¹' P) := by
  ext V
  constructor
  · rintro ⟨f,⟨hf,hm⟩,rfl⟩
    simp only [mem_inter_iff,mem_preimage,source_restrict hf.admissible,mass_eq hf.integrable]
    refine ⟨?_,⟨f,hf,rfl⟩,hm⟩
    rw [source_eq hf.admissible]
    exact boundedSourceWeakDual_mem _ _ _ _ hH
  rintro ⟨_,⟨f,hf,hv⟩,hm⟩
  change mass (restrictInput V) ∈ P at hm
  rw [← hv,mass_eq hf.integrable] at hm
  exact ⟨f,⟨hf,hm⟩,restrict_inj ((source_restrict hf.admissible).trans hv)⟩

theorem compact_slice (hH : 0 ≤ H) {P : Set ℝ} (hP : IsClosed P) :
    IsCompact (source '' sliceBox d H P) := by
  rw [source_slice hH]
  exact (sourceBall_compact _).inter_right
    (((inputs_compact hH).isClosed.preimage restrictInput_continuous).inter
      (hP.preimage ((WeakDual.eval_continuous 1).comp restrictInput_continuous)))

def inSlice (P : Set ℝ) (H : ℝ) (V : InputDual d) (L : ℝ) :=
  ∃ f ∈ sliceBox d H P, Slope f L ∧ source f = V

theorem slice_move (hH : 0 < H) {G : Kernel d} {G' : Fin d → Kernel d} (hG : W11 G G')
    (P : Set ℝ) (i : Fin d) (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, ∀ V ∈ source '' sliceBox d H P, ∀ L : ℝ, 0 ≤ L →
      inSlice P H V L → ∀ s : ℝ, 0 < s → s * (1 + L) ≤ r →
      ∃ w, dist w (rough V (G' i)) < ε ∧
        rough V G + s • w ∈ (fun W => rough W G) '' (source '' sliceBox d H P) ∧
        rough V G - s • w ∈ (fun W => rough W G) '' (source '' sliceBox d H P) := by
  let η := min (H/2) (ε/(2*(1+‖G' i‖)))
  have hη : 0 < η := by unfold η; positivity
  have hη' : 2*η ≤ H := by linarith [show η ≤ H/2 from min_le_left _ _]
  have hη'' : η * ‖G' i‖ ≤ ε/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*(1+‖G' i‖))).mp
      (show η ≤ ε/(2*(1+‖G' i‖)) from min_le_right _ _)
    linarith
  obtain ⟨δ,hδ,hd⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hG.deriv i).tendsto_slope_zero
    (ε/(2*H)) (by positivity)
  refine ⟨min (η/2) (δ/2),by positivity,?_⟩
  rintro _ _ L hL ⟨f,⟨hf,hmass⟩,hl,rfl⟩ s hs hs'
  have hsd : s < δ := by nlinarith [(le_min_iff.mp hs').2]
  have hsl : L*s ≤ η/2 := by nlinarith [(le_min_iff.mp hs').1]
  let a := axis i (s : UnitAddCircle)
  let g := fun x => clip H η (f x)
  have hg : Box H g :=
    ⟨(hf.1.max measurable_const).min measurable_const,
      fun x => (clip_near hη hη' (hf.2 x)).1⟩
  have hgf : Admissible η (fun x => g x - f x) :=
    ⟨hg.1.sub hf.1,fun x => (clip_near hη hη' (hf.2 x)).2⟩
  let B := s⁻¹ • (turn a G - G)
  have hB : ‖B - G' i‖ < ε/(2*H) := by
    have h := hd (x := s) hs.ne' (by simpa [Real.dist_eq,abs_of_pos hs] using hsd)
    simpa [turn_zero,a,B,dist_eq_norm] using h
  let w := rawField B g
  refine ⟨w,?_,?_⟩
  · have h1 : ‖rawField (B - G' i) g‖ < ε/2 := by
      apply (raw_bound hg.admissible _).trans_lt
      have h := (lt_div_iff₀ (by positivity : 0 < 2*H)).mp hB
      linarith
    have h2 := (raw_bound hgf (G' i)).trans hη''
    rw [raw_sub hg.admissible hf.admissible hgf] at h2
    unfold rawField at h1
    rw [map_sub] at h1
    rw [dist_eq_norm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (rough (source g) (G' i)) _).trans_lt
      (by unfold w; unfold rawField at h2 ⊢; linarith only [h1,h2])
  let u := fun x => g (x+a) - g x
  have hu := translate_input hg.admissible a
  have hi : Integrable u := hu.integrable.sub hg.integrable

  have hm : Measurable u := hu.1.sub hg.1
  have hz : (∫ x, u x) = 0 := by
    unfold u
    rw [integral_sub hu.integrable hg.integrable,integral_add_right_eq_self,sub_self]
  have ok (x : Cell d) : f x + u x ∈ Icc 0 H ∧ f x - u x ∈ Icc 0 H := by
    apply clip_feasible (hf.2 x)
    have h := hl x i s
    rw [abs_of_pos hs] at h
    exact h.trans hsl
  have hp : Box H (fun x => f x + u x) := ⟨hf.1.add hm,fun x => (ok x).1⟩
  have hn : Box H (fun x => f x - u x) := ⟨hf.1.sub hm,fun x => (ok x).2⟩
  have hb : Admissible (H+H) u := ⟨hm,fun x =>
    (norm_sub_le _ _).trans (add_le_add (hu.2 _) (hg.admissible.2 _))⟩
  have he : rawField G u = s • w := by
    rw [raw_sub hu hg.admissible hb, raw_translate hg.admissible]
    unfold w B rawField
    rw [map_smul,smul_inv_smul₀ hs.ne',map_sub]
  rw [← he]
  constructor
  · refine ⟨_,⟨_,⟨hp,?_⟩,rfl⟩,?_⟩
    · simpa [integral_add hf.integrable hi,hz] using hmass
    have eq := raw_sub hp.admissible hb (B := H) (by simpa using hf.admissible) G
    simp only [add_sub_cancel_right] at eq
    exact sub_eq_iff_eq_add.mp eq.symm
  · refine ⟨_,⟨_,⟨hn,?_⟩,rfl⟩,?_⟩
    · simpa [integral_sub hf.integrable hi,hz] using hmass
    exact raw_sub hf.admissible hb hn.admissible G

end BlochApprox.ND
