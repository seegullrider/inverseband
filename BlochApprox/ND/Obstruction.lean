import BlochApprox.ND.Moves
import BlochApprox.ND.Observations
import BlochApprox.ND.Translation

/-! Quadratic barriers for convolution with a C¹ kernel on any finite torus. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

noncomputable section
namespace BlochApprox.ND

variable {d : ℕ} {H M : ℝ}

variable {G : Signal d} {G' : Fin d → Signal d}

def field (G : Signal d) (f : Cell d → ℝ) := smooth (charge f) G

def fields (G : Signal d) (H : ℝ) := (fun V => smooth V G) '' inputs d H

theorem field_apply {f : Cell d → ℝ} (hf : Integrable f) (x : Cell d) :
    field G f x = ∫ y, f y * G (x-y) := by
  rw [field,smooth_apply,charge_apply hf]
  rfl

theorem mass_eq {f : Cell d → ℝ} (hf : Integrable f) :
    mass (charge f) = ∫ x, f x := by simp [mass,charge_apply hf]

theorem fields_compact (hH : 0 ≤ H) (G : Signal d) : IsCompact (fields G H) :=
  (inputs_compact hH).image_of_continuousOn ((smooth_continuous hH G).mono inputs_ball)

/-- A positive second variation in at least one translation direction at
each global maximum is sufficient. The direction may depend on the maximum. -/
theorem translation_gap (hH : 0 < H) (hG : Smooth1 G G')
    (J : Signal d → ℝ) (hJ : ContinuousOn J (fields G H)) {m : ℝ}
    (hmax : ∀ f, Box H f → J (field G f) ≤ m)
    (curved : ∀ f, Box H f → J (field G f) = m → ContDiffAt ℝ 2 J (field G f) ∧
      ∃ i, 0 < bend J (field G f) (field (G' i) f)) :
    ∃ a > 0, ∀ f, Box H f → ∀ L : ℝ, 0 ≤ L → Slope f L →
      a ≤ (m - J (field G f)) * (1 + L)^2 := by
  have hF := (smooth_continuous hH.le G).mono inputs_ball
  obtain ⟨a,ha,h⟩ := slope_gap (inputs_compact hH.le) (fun V => smooth V G)
    (fun i V => smooth V (G' i)) J (Realized H) hF
    (fun i => (smooth_continuous hH.le (G' i)).mono inputs_ball)
    (hJ.comp hF (mapsTo_image _ _)) (smooth_move hH hG)
    (m := m) (by rintro _ ⟨f,hf,rfl⟩; exact hmax f hf)
    (by rintro _ ⟨f,hf,rfl⟩; exact curved f hf)
  exact ⟨a,ha,fun f hf L hL hs => h _ ⟨f,hf,rfl⟩ L hL ⟨f,hf,hs,rfl⟩⟩

/-- Abstract two-observation theorem. A translation-stable null space is enough,
even when some nonzero frequencies are invisible. -/
theorem convolution_obstruction (hH : 0 < H) (hG : Smooth1 G G')
    (A D : Signal d → ℝ) (hA : ContinuousOn A (fields G H)) (hD : ContinuousOn D (fields G H))
    (ha : ContDiffAt ℝ 2 A 0) (hd : ContDiffAt ℝ 2 D 0)
    (ha₀ : A 0 = 0) (hd₀ : D 0 = 0) (hd₁ : fderiv ℝ D 0 = 0)
    (hmean : ∀ w, fderiv ℝ A 0 w = ∫ x, w x) (hbound : ∀ f, Box H f → (∫ x, f x) ≤ A (field G f))
    (pos : ∀ w, 0 ≤ bend D 0 w)
    (ker : ∀ w, bend D 0 w = 0 → ∀ a, bend D 0 (shift a w) = 0)
    (flat : ∀ c : ℝ, bend D 0 (ContinuousMap.const (Cell d) c) = 0)
    (sample : ∃ f, Box H f ∧ 0 < bend D 0 (field G f))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g, Box H g ∧ 0 < (∫ x, g x) ∧ (∫ x, g x) < ε ∧
    ∃ a > 0, ∀ f, Box H f → ∀ L : ℝ, 0 ≤ L → Slope f L →
      a ≤ (|A (field G f) - A (field G g)| + |D (field G f) - D (field G g)|) * (1 + L)^2 := by
  let F := fun V => smooth V G
  let Z := fun i V => smooth V (G' i)
  let P := fun V => (F V,fun i => Z i V)
  let T := P '' sourceBall (Signal d) 1
  have hT : IsCompact T :=
    (sourceBall_compact _).image_of_continuousOn
      ((smooth_continuous one_pos.le G).prodMk
        (continuousOn_pi.mpr fun i => smooth_continuous one_pos.le (G' i)))
  have bounds (V : Functional d) (hV : V ∈ inputs d H) :
      0 ≤ mass V ∧ mass V ≤ A (F V) ∧ ‖F V‖ ≤ (‖G‖+1) * mass V := by
    have hm := (norm_nonneg _).trans (inputs_mass hV)
    refine ⟨hm,?_,?_⟩
    · obtain ⟨f,hf,rfl⟩ := hV
      rw [mass_eq hf.integrable]
      exact hbound f hf
    · rw [mul_comm]
      exact (smooth_norm V G).trans (mul_le_mul (inputs_mass hV) (le_of_lt (lt_add_one _))
        (norm_nonneg _) hm)
  have ht : ∃ V ∈ inputs d H, 0 < bend D 0 (F V) ∧
      ∀ s ∈ Ioc (0:ℝ) 1, s • F V ∈ F '' inputs d H := by
    obtain ⟨f,hf,h⟩ := sample
    have hv : charge f ∈ inputs d H := ⟨f,hf,rfl⟩
    exact ⟨charge f,hv,h,fun s hs => ⟨s • charge f,inputs_scale hv ⟨hs.1.le,hs.2⟩,smooth_smul _ _ _⟩⟩
  have hn (V : Functional d) (hV : V ∈ inputs d H) (hp : 0 < mass V) :
      ∃ y ∈ T, F V = mass V • y.1 ∧ ∀ i, Z i V = mass V • y.2 i := by
    let W := (mass V)⁻¹ • V
    have he : mass V • W = V := smul_inv_smul₀ hp.ne' V
    have hw : W ∈ sourceBall (Signal d) 1 := by
      rw [mem_sourceBall]
      unfold W
      rw [map_smul]
      refine (norm_smul_le (mass V)⁻¹ (WeakDual.toNormedDual V)).trans ?_
      rw [Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hp,mul_one]
      exact inputs_mass hV
    refine ⟨P W,mem_image_of_mem _ hw,?_,fun i => ?_⟩
    · exact (congrArg F he).symm.trans (smooth_smul _ W G)
    · exact (congrArg (Z i) he).symm.trans (smooth_smul _ W (G' i))
  have dir : ∀ y ∈ T, 0 < bend D 0 y.1 →
      ∃ i, 0 < bend D 0 (y.2 i) ∧ fderiv ℝ A 0 (y.2 i) = 0 := by
    rintro _ ⟨W,_,rfl⟩ hw
    have h := smooth_deriv W hG
    obtain ⟨i,hi⟩ := detect_direction pos ker flat h hw
    exact ⟨i,hi,(hmean _).trans (mean_deriv h i)⟩
  obtain ⟨_,⟨g,hg,rfl⟩,hm,hm',a,ha',gap⟩ := two_observations (inputs_compact hH.le)
    F Z mass A D (Realized H) ((smooth_continuous hH.le _).mono inputs_ball)
    (fun i => (smooth_continuous hH.le _).mono inputs_ball)
    hA hD ha hd ha₀ hd₀ hd₁ (by positivity : 0 < ‖G‖+1) bounds ht hT hn dir (smooth_move hH hG) hε
  rw [mass_eq hg.integrable] at hm hm'
  exact ⟨g,hg,hm,hm',a,ha',fun f hf L hL hs => gap _ ⟨f,hf,rfl⟩ L hL ⟨f,hf,hs,rfl⟩⟩

end BlochApprox.ND
