import BlochApprox.ND
import BlochApprox.FourierDifferential
import BlochApprox.ProfileDistance
import BlochApprox.ProfileLimit
import BlochApprox.SharpTargets

/-! Sharp Fourier approximation of Bloch eigenvalue profiles.

See `BlochApprox.ND` for arbitrary dimension, kernels and observation windows.
The declarations below are the original planar Gaussian results.
-/

open MeasureTheory Set Asymptotics Filter
open BlochApprox.Harmonics BlochApprox.Harmonics.Many

namespace BlochApprox

/-- Hausdorff distance between full and polynomial profile images in the
Hilbert space with root-mean-square normalization. -/
theorem sharp_hausdorff (B : Momentum ≃L[ℝ] Momentum) {c M σ : ℝ}
    (hc : 0 < c) (hM : 0 < M) (hσ : 0 < σ) {N : ℕ} (hN : 0 < N) :
    IsTheta atTop
      (fun p => Metric.hausdorffDist (fullSet B hc hσ M N) (polynomialSet B hc hσ M N p))
      (fun p : ℕ => 1/(p:ℝ)^2) :=
  hausdorff_rate B hc hσ hM hN

/-- The same rate for the uniform difference of the two distance functions.
Each cutoff constrains the function before Gaussian convolution. -/
theorem sharp_rate (B : Momentum ≃L[ℝ] Momentum) {c M σ : ℝ}
    (hc : 0 < c) (hM : 0 < M) (hσ : 0 < σ) {N : ℕ} (hN : 0 < N) :
    IsTheta atTop (fun p : ℕ => sSup (range fun T : Fin N → Lp ℝ 2 (brillouinMeasure B) =>
      sInf (firstZoneGaussianRms B c T (M:=M) hσ '' boundedCutoff p) -
      sInf (firstZoneGaussianRms B c T (M:=M) hσ '' univ))) (fun p => 1/(p:ℝ)^2) :=
  (general_theta B hc hM hσ hN).2

end BlochApprox

#print axioms BlochApprox.sharp_hausdorff
#print axioms BlochApprox.sharp_rate

#print axioms BlochApprox.ND.sharp_rate
#print axioms BlochApprox.ND.sharp_hausdorff
#print axioms BlochApprox.ND.two_averages
