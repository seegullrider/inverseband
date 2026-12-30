import BlochApprox.ND.Inputs
import BlochApprox.OrderedProfiles

/-! Fourier synthesis and multiplication by a continuous real potential.
All Fourier modes are retained. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace BlochApprox.ND

open BlochApprox.Harmonics

variable {d : ℕ} {c M : ℝ}

local instance fact_two : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
local instance fact_infty : Fact (1 ≤ (∞:ℝ≥0∞)) := ⟨le_top⟩

abbrev Waves (d : ℕ) := Lp ℂ 2 (volume : Measure (ND.Cell d))
abbrev Op (d : ℕ) := Modes d →L[ℂ] Modes d


local instance fact_unit : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

theorem volumeD : (volume : Measure (ND.Cell d)) =
    Measure.pi (fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
  rw [volume_pi]
  have h : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp
  simp_rw [h]

theorem exists_fourierD : ∃ F : Waves d ≃ₗᵢ[ℂ] Modes d,
    ∀ (u : Waves d) j, F u j = ∫ x, UnitAddTorus.mFourier (-j) x * u x := by
  unfold Waves
  rw [volumeD]
  refine ⟨(UnitAddTorus.mFourierBasis (d := Fin d)).repr,fun u j => ?_⟩
  exact UnitAddTorus.mFourierBasis_repr u j

def fourierD : Waves d ≃ₗᵢ[ℂ] Modes d := exists_fourierD.choose

theorem fourierD_apply (u : Waves d) (j : GridD d) :
    fourierD u j = ∫ x, UnitAddTorus.mFourier (-j) x * u x :=
  exists_fourierD.choose_spec u j

def synthesis : Modes d →ₗᵢ[ℝ] Waves d where
  toLinearMap := fourierD.symm.toLinearIsometry.toLinearMap.restrictScalars ℝ
  norm_map' := fourierD.symm.norm_map

def potentialDual (v : Signal d) :=
  boundedSourceWeakDual volume v v.continuous.measurable v.norm_coe_le_norm

theorem mem_top (v : Signal d) : MemLp (fun x => (v x : ℂ)) ∞ volume := by
  apply MemLp.of_bound (Complex.continuous_ofReal.comp v.continuous).aestronglyMeasurable ‖v‖
  exact Eventually.of_forall fun x => by simpa using v.norm_coe_le_norm x

def mulWave (v : Signal d) : Waves d →L[ℂ] Waves d :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 ((mem_top v).toLp _)

theorem mulWave_ae (v : Signal d) (f : Waves d) :
    mulWave v f =ᵐ[volume] fun x => (v x : ℂ) * f x := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := (2 : ℝ≥0∞))
    ((mem_top v).toLp _) f, (mem_top v).coeFn_toLp] with x hm hu
  change mulWave v f x = (mem_top v).toLp _ x * f x at hm
  rw [hm, hu]

def op (v : Signal d) : Op d :=
  fourierD.toLinearIsometry.toContinuousLinearMap.comp
    ((mulWave v).comp fourierD.symm.toLinearIsometry.toContinuousLinearMap)

theorem op_wave (v : Signal d) (u : Modes d) :
    fourierD.symm (op v u) = mulWave v (fourierD.symm u) :=
  fourierD.symm_apply_apply _

theorem op_symmetric (v : Signal d) : (op v).toLinearMap.IsSymmetric := by
  intro u w
  change ⟪op v u,w⟫_ℂ = ⟪u,op v w⟫_ℂ
  rw [← fourierD.symm.inner_map_map (op v u) w,← fourierD.symm.inner_map_map u (op v w),
    op_wave,op_wave,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mulWave_ae v (fourierD.symm u),mulWave_ae v (fourierD.symm w)] with x hf hg
  simp only [RCLike.inner_apply,hf,hg,map_mul,Complex.conj_ofReal]
  ring

theorem op_pair (v : Signal d) (u : Modes d) :
    ⟪u, op v u⟫_ℂ = (potentialDual v (waveDensity volume (synthesis u)) : ℂ) := by
  rw [← fourierD.symm.inner_map_map u (op v u),op_wave,L2.inner_def,potentialDual,
    boundedSourceWeakDual_apply,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [mulWave_ae v (fourierD.symm u),waveDensity_ae volume (synthesis u)] with x hx hd
  change waveDensity volume (synthesis u) x = ‖fourierD.symm u x‖ ^ 2 at hd
  simp only [RCLike.inner_apply,hx,hd,Complex.ofReal_mul,Complex.sq_norm]
  rw [mul_assoc,Complex.mul_conj]

theorem op_bound (v : Signal d) (u : Modes d) : ‖op v u‖ ≤ ‖v‖ * ‖u‖ := by
  rw [← fourierD.symm.norm_map (op v u),op_wave,← fourierD.symm.norm_map u]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mulWave_ae v (fourierD.symm u)] with x hx
  rw [hx,norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (v.norm_coe_le_norm x) (norm_nonneg _)

theorem op_add (v w : Signal d) : op (v+w) = op v + op w := by
  apply ContinuousLinearMap.ext
  intro u
  apply fourierD.symm.injective
  rw [op_wave,ContinuousLinearMap.add_apply,map_add,op_wave,op_wave]
  apply Lp.ext
  let z := fourierD.symm u
  filter_upwards [mulWave_ae (v+w) z, mulWave_ae v z, mulWave_ae w z,
    Lp.coeFn_add (mulWave v z) (mulWave w z)] with x hx hv hw ha
  change mulWave (v+w) z x = (mulWave v z + mulWave w z) x
  rw [hx,ha,Pi.add_apply,hv,hw,ContinuousMap.add_apply,Complex.ofReal_add,add_mul]

theorem op_smul (a : ℝ) (v : Signal d) : op (a • v) = a • op v := by
  apply ContinuousLinearMap.ext
  intro u
  apply fourierD.symm.injective
  rw [op_wave,ContinuousLinearMap.smul_apply,← Complex.coe_smul,map_smul,op_wave]
  apply Lp.ext
  let z := fourierD.symm u
  filter_upwards [mulWave_ae (a • v) z, mulWave_ae v z,
    Lp.coeFn_smul (a : ℂ) (mulWave v z)] with x hx hv ha
  change mulWave (a • v) z x = ((a : ℂ) • mulWave v z) x
  rw [hx,ha,Pi.smul_apply,hv,ContinuousMap.smul_apply,smul_eq_mul,smul_eq_mul,
    Complex.ofReal_mul,mul_assoc]

def potential : Signal d →L[ℝ] Op d :=
  LinearMap.mkContinuous
    { toFun := op
      map_add' := op_add
      map_smul' := op_smul }
    1 (fun v => by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound (op v) (norm_nonneg _) (op_bound v))

theorem potential_apply (v : Signal d) : potential v = op v := rfl

theorem op_const (a : ℝ) (u : Modes d) :
    op (ContinuousMap.const (ND.Cell d) a) u = (a : ℂ) • u := by
  apply fourierD.symm.injective
  rw [op_wave,map_smul]
  apply Lp.ext
  filter_upwards [mulWave_ae (ContinuousMap.const (ND.Cell d) a) (fourierD.symm u),
    Lp.coeFn_smul (a : ℂ) (fourierD.symm u)] with x hx ha
  rw [hx,ha]
  rfl

theorem op_neg (v : Signal d) : op (-v) = -op v := map_neg (potential (d := d)) v

theorem op_sub (v w : Signal d) : op (v-w) = op v - op w := map_sub (potential (d := d)) v w

end BlochApprox.ND
