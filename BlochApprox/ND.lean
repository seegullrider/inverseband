import BlochApprox.ND.Cosine
import BlochApprox.ND.Infinite
import BlochApprox.ND.SlopeSharp
import BlochApprox.ND.TwoMeans

/-! # Sharp approximation in arbitrary dimension

The main results are `BlochApprox.ND.sharp_sandwich`, `BlochApprox.ND.joint_sandwich`,
`BlochApprox.ND.sharp_rate` and `BlochApprox.ND.sharp_hausdorff`. The abstract
argument is in `BlochApprox.ND.convolution_obstruction`. For data consisting of
just two ordinary averages, see `BlochApprox.ND.two_averages`.
-/
