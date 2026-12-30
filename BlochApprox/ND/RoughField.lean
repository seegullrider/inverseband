import BlochApprox.ND.WeakKernel
import BlochApprox.ND.Sample

/-! Convolution of a bounded measurable source with an L¹ kernel. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators

noncomputable section
namespace BlochApprox.ND
variable {d : ℕ} {H : ℝ}
local instance : Fact (1 ≤ (1:ℝ≥0∞)) := ⟨le_rfl⟩

variable {f : Cell d → ℝ}

def mirror : Kernel d →ₗᵢ[ℝ] Kernel d :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (Measure.measurePreserving_neg volume)

def rough (V : InputDual d) : Kernel d →L[ℝ] Signal d :=
  LinearMap.mkContinuous
    { toFun := fun G => ⟨fun x => V (mirror (turn x G)),
        V.continuous.comp (mirror.continuous.comp (continuous_turn G))⟩
      map_add' := fun G K => by ext; simp
      map_smul' := fun c G => by ext; simp }
    ‖WeakDual.toNormedDual V‖ (fun G => by
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
      simpa using (WeakDual.toNormedDual V).le_opNorm (mirror (turn x G)))

theorem rough_apply (V : InputDual d) (G : Kernel d) (x : Cell d) :
    rough V G x = V (mirror (turn x G)) := rfl

theorem rough_cont (hH : 0 ≤ H) (G : Kernel d) :
    ContinuousOn (fun V => rough V G) (sourceBall (Kernel d) H) := by
  intro V hV
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [eventually_uniform_pairing hH
    (isCompact_range (mirror.continuous.comp (continuous_turn G))) hV he] with W hW
  exact (ContinuousMap.dist_lt_iff he).mpr fun x => hW _ (mem_range_self x)

open Classical in
def source (f : Cell d → ℝ) : InputDual d :=
  if h : ∃ M, Admissible M f then
    boundedSourceWeakDual volume f h.choose_spec.1 h.choose_spec.2
  else 0

theorem source_eq (h : Admissible H f) :
    source f = boundedSourceWeakDual volume f h.1 h.2 := by
  rw [source,dif_pos (show ∃ M, Admissible M f from ⟨H,h⟩)]
  apply WeakDual.toNormedDual.injective
  ext
  rfl

theorem source_restrict (h : Admissible H f) :
    restrictInput (source f) = charge f := by rw [source_eq h,restrictInput_eq h]

theorem restrict_inj : Function.Injective (restrictInput (d := d)) := by
  intro V W h
  apply WeakDual.toNormedDual.injective
  exact ContinuousLinearMap.ext (congrFun (dense_embed.equalizer
    (WeakDual.toNormedDual V).continuous (WeakDual.toNormedDual W).continuous
    (funext fun x => DFunLike.congr_fun h x)))

def rawField (G : Kernel d) (f : Cell d → ℝ) := rough (source f) G

theorem raw_apply (h : Admissible H f) (G : Kernel d) (x : Cell d) :
    rawField G f x = ∫ y, f y * G (x-y) := by
  rw [rawField,rough_apply,source_eq h]
  change (∫ y, f y * mirror (turn x G) y) = _
  apply integral_congr_ae
  have hm := Measure.measurePreserving_neg (volume : Measure (Cell d))
  filter_upwards [Lp.coeFn_compMeasurePreserving (turn x G) hm,
    hm.quasiMeasurePreserving.ae (turn_ae G x)] with y hy hz
  change f y * Lp.compMeasurePreserving _ hm (turn x G) y = _
  rw [hy, Function.comp_apply]
  change turn x G (-y) = G (-y+x) at hz
  rw [hz,add_comm,sub_eq_add_neg]

theorem raw_bound (h : Admissible H f) (G : Kernel d) :
    ‖rawField G f‖ ≤ H * ‖G‖ := by
  have hH := (norm_nonneg _).trans (h.2 0)
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  have hv : source f ∈ sourceBall (Kernel d) H := by
    rw [source_eq h]
    exact boundedSourceWeakDual_mem _ _ _ _ hH
  exact ((WeakDual.toNormedDual (source f)).le_opNorm (mirror (turn x G))).trans
    (by simpa using mul_le_mul_of_nonneg_right (mem_sourceBall.mp hv) (norm_nonneg G))


theorem raw_embed (h : Admissible H f) (g : Signal d) :
    rawField (embed g) f = field g f := by
  ext x
  rw [raw_apply h,field_apply h.integrable]
  have hm : MeasurePreserving (fun y : Cell d => x-y) volume volume := by
    simpa [Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
  apply integral_congr_ae
  filter_upwards [hm.quasiMeasurePreserving.ae
    (show ⇑(embed g) =ᵐ[volume] g from ContinuousMap.coeFn_toLp volume g)] with y hy
  rw [hy]

theorem raw_translate (h : Admissible H f) (a : Cell d) (G : Kernel d) :
    rawField G (fun x => f (x+a)) = rawField (turn a G) f := by
  ext x
  rw [raw_apply (translate_input h a),raw_apply h,
    ← integral_add_right_eq_self (fun y => f y * turn a G (x-y)) a]
  have hm : MeasurePreserving (fun y : Cell d => x-(y+a)) volume volume := by
    simpa [Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_left volume x).comp
        ((Measure.measurePreserving_neg volume).comp (measurePreserving_add_right volume a))
  apply integral_congr_ae
  filter_upwards [hm.quasiMeasurePreserving.ae (turn_ae G a)] with y hy
  change turn a G (x-(y+a)) = G (x-(y+a)+a) at hy
  rw [hy,← sub_sub,sub_add_cancel]

theorem raw_shift (h : Admissible H f) (a : Cell d) (G : Kernel d) :
    shift a (rawField G f) = rawField (turn a G) f := by
  rw [← raw_translate h]
  ext x
  rw [shift_apply,raw_apply h,raw_apply (translate_input h a),
    ← integral_add_right_eq_self (fun y => f y * G (x+a-y)) a]
  simp

theorem raw_smooth (hf : Admissible H f) {G : Kernel d} {D : Fin d → Kernel d}
    (h : W11 G D) : Smooth1 (rawField G f) (fun i => rawField (D i) f) := by
  intro i
  simp_rw [raw_shift hf]
  exact (rough (source f)).hasFDerivAt.comp_hasDerivAt _ (h.deriv i)

theorem raw_sub {g : Cell d → ℝ} {A B : ℝ} (hf : Admissible H f) (hg : Admissible A g)
    (hk : Admissible B (fun x => f x - g x)) (G : Kernel d) :
    rawField G (fun x => f x - g x) = rawField G f - rawField G g := by
  have e : source (fun x => f x - g x) = source f - source g := by
    apply restrict_inj
    rw [source_restrict hk,charge_sub hf.integrable hg.integrable,
      ← source_restrict hf, ← source_restrict hg]
    rfl
  unfold rawField
  rw [e]
  ext
  rfl

end BlochApprox.ND
