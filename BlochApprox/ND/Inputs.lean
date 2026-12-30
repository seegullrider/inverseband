import BlochApprox.ND.Torus

/-! Measurable box constraints, compactness and mass normalization. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

noncomputable section
namespace BlochApprox.ND

variable {d : ℕ} {H M : ℝ}

/-- The box of nonnegative sources with height H. -/
def Box (H : ℝ) (f : Cell d → ℝ) := Measurable f ∧ ∀ x, f x ∈ Icc 0 H

/-- The symmetric amplitude constraint in the spectral problem. -/
def Admissible (M : ℝ) (U : Cell d → ℝ) := Measurable U ∧ ∀ x, ‖U x‖ ≤ M

variable {f : Cell d → ℝ}

theorem Admissible.integrable (hf : Admissible M f) : Integrable f :=
  (integrable_const M).mono' hf.1.aestronglyMeasurable (ae_of_all _ hf.2)

theorem Box.admissible (hf : Box H f) : Admissible H f :=
  ⟨hf.1,fun x => by rw [Real.norm_of_nonneg (hf.2 x).1]; exact (hf.2 x).2⟩

theorem Box.integrable (hf : Box H f) : Integrable f := hf.admissible.integrable

theorem int_mul_signal (hf : Integrable f) (v : Signal d) :
    Integrable (fun x => f x * v x) := by
  simp_rw [mul_comm (f _)]
  exact hf.bdd_mul v.continuous.aestronglyMeasurable ⟨‖v‖,v.norm_coe_le_norm⟩

theorem int_mul_le (hf : Integrable f) (v : Signal d) :
    ‖∫ x, f x * v x‖ ≤ (∫ x, ‖f x‖) * ‖v‖ := by
  apply le_trans (norm_integral_le_integral_norm _)
  rw [← integral_mul_const]
  apply integral_mono (int_mul_signal hf v).norm (hf.norm.mul_const _)
  intro x
  simp only [norm_mul]
  exact mul_le_mul_of_nonneg_left (v.norm_coe_le_norm _) (norm_nonneg _)

def chargeAux (f : Cell d → ℝ) (hf : Integrable f) : Signal d →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ x, f x * v x
      map_add' := fun v w => by
        simp only [ContinuousMap.add_apply,mul_add]
        exact integral_add (int_mul_signal hf v) (int_mul_signal hf w)
      map_smul' := fun c v => by
        simp only [RingHom.id_apply,ContinuousMap.smul_apply,smul_eq_mul]
        simp_rw [mul_left_comm (f _) c]
        rw [integral_const_mul] }
    (∫ x, ‖f x‖) (int_mul_le hf)

open Classical in
def charge (f : Cell d → ℝ) : Functional d :=
  if hf : Integrable f then WeakDual.toNormedDual.symm (chargeAux f hf) else 0

theorem charge_apply (hf : Integrable f) (v : Signal d) :
    charge f v = ∫ x, f x * v x := by
  rw [charge,dif_pos hf]
  rfl

theorem charge_norm (hf : Integrable f) :
    ‖WeakDual.toNormedDual (charge f)‖ ≤ ∫ x, ‖f x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg (fun x => norm_nonneg _)) ?_
  intro v
  change ‖charge f v‖ ≤ _
  rw [charge_apply hf]
  exact int_mul_le hf v

theorem Admissible.charge_mem (hf : Admissible M f) : charge f ∈ sourceBall (Signal d) M := by
  apply mem_sourceBall.2
  refine (charge_norm hf.integrable).trans ?_
  simpa using integral_mono hf.integrable.norm (integrable_const M) hf.2

def mass (V : Functional d) : ℝ := V 1

theorem Box.norm_le_mass (hf : Box H f) : ‖WeakDual.toNormedDual (charge f)‖ ≤ mass (charge f) := by
  refine (charge_norm hf.integrable).trans ?_
  simp [mass,charge_apply hf.integrable,Real.norm_of_nonneg (hf.2 _).1]

def inputs (d : ℕ) (H : ℝ) : Set (Functional d) :=
  {V | ∃ f : Cell d → ℝ, Box H f ∧ charge f = V}

theorem inputs_ball : inputs d H ⊆ sourceBall (Signal d) H := by
  rintro _ ⟨f,hf,rfl⟩
  exact hf.admissible.charge_mem

theorem inputs_mass {V : Functional d} (hV : V ∈ inputs d H) :
    ‖WeakDual.toNormedDual V‖ ≤ mass V := by
  obtain ⟨f,hf,rfl⟩ := hV
  exact hf.norm_le_mass

theorem funext_charge {V W : Functional d} (h : ∀ v, V v = W v) : V = W :=
  WeakDual.toNormedDual.injective (ContinuousLinearMap.ext h)

theorem inputs_scale {V : Functional d} (hV : V ∈ inputs d H) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    s • V ∈ inputs d H := by
  obtain ⟨f,hf,rfl⟩ := hV
  refine ⟨fun x => s * f x, ⟨measurable_const.mul hf.1,fun x =>
    ⟨mul_nonneg hs.1 (hf.2 x).1,(mul_le_of_le_one_left (hf.2 x).1 hs.2).trans (hf.2 x).2⟩⟩,?_⟩
  apply funext_charge
  intro v
  rw [charge_apply (hf.integrable.const_mul s)]
  change _ = s * charge f v
  simp_rw [charge_apply hf.integrable, mul_assoc, integral_const_mul]

local instance fact_one : Fact (1 ≤ (1:ℝ≥0∞)) := ⟨le_rfl⟩

abbrev InputDual (d : ℕ) := WeakDual ℝ (Lp ℝ 1 (volume : Measure (Cell d)))

def restrictInput (V : InputDual d) : Functional d :=
  WeakDual.toNormedDual.symm ((WeakDual.toNormedDual V).comp (ContinuousMap.toLp 1 volume ℝ))

theorem restrictInput_continuous : Continuous (restrictInput (d := d)) := by
  apply WeakDual.continuous_of_continuous_eval
  intro v
  exact WeakDual.eval_continuous ((ContinuousMap.toLp 1 volume ℝ) v)

theorem restrictInput_eq (hf : Admissible M f) :
    restrictInput (boundedSourceWeakDual volume f hf.1 hf.2) = charge f := by
  apply funext_charge
  intro v
  rw [charge_apply hf.integrable]
  change (∫ x, f x * (ContinuousMap.toLp 1 volume ℝ v) x) = _
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) volume v] with x hx
  rw [hx]

theorem charge_add {g : Cell d → ℝ} (hf : Integrable f) (hg : Integrable g) :
    charge (fun x => f x + g x) = charge f + charge g := by
  apply funext_charge
  intro v
  change charge _ v = charge f v + charge g v
  rw [charge_apply (f := fun x => f x + g x) (hf.add hg),charge_apply hf,charge_apply hg]
  simp_rw [add_mul,
    integral_add (int_mul_signal hf v) (int_mul_signal hg v)]

theorem charge_sub {g : Cell d → ℝ} (hf : Integrable f) (hg : Integrable g) :
    charge (fun x => f x - g x) = charge f - charge g := by
  apply funext_charge
  intro v
  change charge _ v = charge f v - charge g v
  rw [charge_apply (f := fun x => f x - g x) (hf.sub hg),charge_apply hf,charge_apply hg]
  simp_rw [sub_mul,
    integral_sub (int_mul_signal hf v) (int_mul_signal hg v)]

theorem inputs_compact (hH : 0 ≤ H) : IsCompact (inputs d H) := by
  let c : Cell d → ℝ := fun _ => H/2
  let P (V : InputDual d) := charge c + restrictInput V
  have eq : inputs d H = P '' sourceBall (Lp ℝ 1 (volume : Measure (Cell d))) (H/2) := by
    ext V
    constructor
    · rintro ⟨g,hg,rfl⟩
      let f := fun x => g x - H/2
      have hf : Admissible (H/2) f := by
        refine ⟨hg.1.sub measurable_const,fun x => ?_⟩
        rw [Real.norm_eq_abs,abs_le]
        unfold f
        constructor <;> linarith [(hg.2 x).1,(hg.2 x).2]
      refine ⟨_,boundedSourceWeakDual_mem volume f hf.1 hf.2 (by positivity),?_⟩
      unfold P
      rw [restrictInput_eq hf, ← charge_add (integrable_const _) hf.integrable]
      congr 1
      ext x
      change H / 2 + (g x - H/2) = g x
      ring
    · rintro ⟨W,hW,rfl⟩
      obtain ⟨f,hm,hb,rfl⟩ := weakSource_exists_bounded_representative volume (by positivity : 0 ≤ H/2) W hW
      have hf : Admissible (H/2) f := ⟨hm,hb⟩
      refine ⟨fun x => H/2 + f x,⟨measurable_const.add hm,fun x => ?_⟩,?_⟩
      · have he := hb x
        rw [Real.norm_eq_abs,abs_le] at he
        constructor <;> linarith
      · unfold P c
        rw [restrictInput_eq hf,charge_add (integrable_const _) hf.integrable]
  rw [eq]
  exact (sourceBall_compact _).image (continuous_const.add restrictInput_continuous)


end BlochApprox.ND
