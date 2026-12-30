import BlochApprox
import Lean.Util.CollectAxioms

/-! Run with `lake env lean -DwarningAsError=true Audit.lean`. -/

#check BlochApprox.sharp_hausdorff
#check BlochApprox.sharp_rate
#check BlochApprox.Harmonics.Many.general_sandwich
#check BlochApprox.Harmonics.Many.tendsto_zero_iff

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [
      ``BlochApprox.sharp_hausdorff,
      ``BlochApprox.sharp_rate,
      ``BlochApprox.Harmonics.exists_bloch_periodicH2,
      ``BlochApprox.Harmonics.planeWave_covariant_laplacian,
      ``BlochApprox.Harmonics.Many.hausdorff_eq,
      ``BlochApprox.Harmonics.Many.worst_eq_worstFit,
      ``BlochApprox.Harmonics.Many.general_sandwich,
      ``BlochApprox.Harmonics.Response.obstruction,
      ``BlochApprox.Harmonics.Many.error_limit,
      ``BlochApprox.Harmonics.Many.tendsto_zero_iff,
      ``BlochApprox.Harmonics.Many.infinitely_many_targets] do
    let axioms ← collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{decl} has an unexpected dependency {ax}"
    logInfo m!"{decl} depends on {axioms}"
