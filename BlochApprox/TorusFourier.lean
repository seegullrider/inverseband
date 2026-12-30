import BlochApprox.FejerMultipliers
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! The exact Fourier isometry for the two-dimensional cell with normalized Haar measure. -/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal

noncomputable section

namespace BlochApprox.Harmonics

local instance instTorusFourierPositiveOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instTorusFourierLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- All reciprocal modes, with no truncation in the wave space. -/
abbrev GridD (D : ℕ) := Fin D → ℤ
abbrev Modes (D : ℕ) := lp (fun _ : GridD D => ℂ) 2

abbrev Grid := GridD 2
abbrev TorusCoordinates := Fin 2 → UnitCircle
abbrev coordinateMeasure : Measure TorusCoordinates := Measure.pi fun _ => circleMeasure
abbrev CoeffSpace := Modes 2
abbrev CellWaves := Lp ℂ 2 cellMeasure

def coordinateEquiv : TorusCoordinates ≃ᵐ Cell := MeasurableEquiv.finTwoArrow

theorem coordinateEquiv_measurePreserving :
    MeasurePreserving coordinateEquiv coordinateMeasure cellMeasure :=
  measurePreserving_finTwoArrow circleMeasure

def cellToCoordinates : CellWaves ≃ₗᵢ[ℂ] Lp ℂ 2 coordinateMeasure :=
  LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ ℂ coordinateEquiv coordinateEquiv_measurePreserving)
    (by
      intro f
      let h := coordinateEquiv_measurePreserving.symm
      refine ⟨Lp.compMeasurePreserving coordinateEquiv.symm h f, ?_⟩
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving coordinateEquiv.symm h f) coordinateEquiv_measurePreserving,
        coordinateEquiv_measurePreserving.quasiMeasurePreserving.ae
          (Lp.coeFn_compMeasurePreserving f h)] with x h₁ h₂
      change Lp.compMeasurePreserving coordinateEquiv coordinateEquiv_measurePreserving
        (Lp.compMeasurePreserving coordinateEquiv.symm h f) x = f x
      change Lp.compMeasurePreserving coordinateEquiv coordinateEquiv_measurePreserving
        (Lp.compMeasurePreserving coordinateEquiv.symm h f) x =
          Lp.compMeasurePreserving coordinateEquiv.symm h f (coordinateEquiv x) at h₁
      change Lp.compMeasurePreserving coordinateEquiv.symm h f (coordinateEquiv x) =
        f (coordinateEquiv.symm (coordinateEquiv x)) at h₂
      rw [h₁, h₂, coordinateEquiv.symm_apply_apply])

def cellFourierTransform : CellWaves ≃ₗᵢ[ℂ] CoeffSpace :=
  cellToCoordinates.trans (UnitAddTorus.mFourierBasis (d := Fin 2)).repr

theorem cellFourierTransform_apply (f : CellWaves) (n : Grid) :
    cellFourierTransform f n =
      ∫ x, cellCharacter (-(n 0, n 1)) x * f x ∂cellMeasure := by
  change (UnitAddTorus.mFourierBasis (d := Fin 2)).repr (cellToCoordinates f) n = _
  rw [UnitAddTorus.mFourierBasis_repr, UnitAddTorus.mFourierCoeff]
  change (∫ t, UnitAddTorus.mFourier (-n) t • cellToCoordinates f t ∂coordinateMeasure) = _
  rw [← coordinateEquiv_measurePreserving.integral_comp' (fun x =>
    cellCharacter (-(n 0, n 1)) x * f x)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving f coordinateEquiv_measurePreserving] with t ht
  have he : UnitAddTorus.mFourier (-n) t =
      cellCharacter (-(n 0, n 1)) (coordinateEquiv t) := by
    simp [UnitAddTorus.mFourier, Fin.prod_univ_two, cellCharacter,
      coordinateEquiv, MeasurableEquiv.finTwoArrow]
  change UnitAddTorus.mFourier (-n) t * cellToCoordinates f t =
    cellCharacter (-(n 0, n 1)) (coordinateEquiv t) * f (coordinateEquiv t)
  change cellToCoordinates f t = f (coordinateEquiv t) at ht
  rw [he, ht]

def cellSynthesis : CoeffSpace →ₗᵢ[ℝ] CellWaves where
  toLinearMap := cellFourierTransform.symm.toLinearIsometry.toLinearMap.restrictScalars ℝ
  norm_map' := cellFourierTransform.symm.norm_map

theorem cellSynthesis_surjective : Function.Surjective cellSynthesis :=
  cellFourierTransform.symm.surjective

end BlochApprox.Harmonics

#print axioms BlochApprox.Harmonics.cellFourierTransform_apply
#print axioms BlochApprox.Harmonics.cellSynthesis_surjective
