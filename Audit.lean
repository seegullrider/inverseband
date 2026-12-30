import BlochApprox
import Lean.Util.CollectAxioms

/-! Run with `lake env lean -DwarningAsError=true Audit.lean`. -/

#check BlochApprox.ND.maximum_gap
#check BlochApprox.ND.translation_gap_fixed_mass
#check BlochApprox.ND.translation_gap_w11
#check BlochApprox.ND.Quartic.counterexample
#check BlochApprox.ND.Quartic.quartic_family
#check BlochApprox.ND.sharp_sandwich
#check BlochApprox.ND.sharp_sandwich_c1
#check BlochApprox.ND.first_order_upper
#check BlochApprox.ND.sharp_rate
#check BlochApprox.ND.joint_sandwich
#check BlochApprox.ND.two_averages
#check BlochApprox.ND.convolution_obstruction
#check BlochApprox.ND.sharp_hausdorff
#check BlochApprox.ND.tendsto_zero_iff
#check BlochApprox.sharp_hausdorff
#check BlochApprox.sharp_rate
#check BlochApprox.Harmonics.Many.general_sandwich
#check BlochApprox.Harmonics.Many.tendsto_zero_iff

/- Check every theorem in the project, including private auxiliary lemmas,
and all declarations reachable from its type or proof. Reuse Lean's visited set between declarations. -/
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut state : CollectAxioms.State := {}
  let mut modules := 0
  let mut theorems := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if (`BlochApprox).isPrefixOf modName then
      modules := modules + 1
      for info in data.constants do
        unless info.isTheorem do continue
        theorems := theorems + 1
        let (_, next) := ((CollectAxioms.collect info.name).run env).run state
        for ax in next.axioms do
          unless allowed.contains ax do
            throwError "{info.name} has an unexpected dependency {ax}"
        state := next
  if theorems == 0 then
    throwError "No BlochApprox theorems found"
  logInfo m!"Checked {theorems} theorem declarations across {modules} modules"
  logInfo m!"Theorem dependencies on axioms: {state.axioms}"
