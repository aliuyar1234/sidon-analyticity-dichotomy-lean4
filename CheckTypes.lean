import Audit
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Inspect the elaborated types, including implicit arguments, and check the
transitive kernel dependencies of every public statement in Audit. -/

open Lean

run_cmd do
  let env ← getEnv
  let targets := #[``Green96.sidon_analyticity, ``Green96.green_96,
    ``Green96.sidon_analyticity_exclusive, ``Green96.sidon_characterization,
    ``Green96.stieltjes_dichotomy, ``Green96.interpolation_equivalence,
    ``Green96.analyticity_equivalence]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in targets do
    let info ← getConstInfo decl
    unless info.isTheorem do throwError "{decl} is not a theorem"
    let cs := info.type.getUsedConstants
    for c in cs do
      let some i := env.getModuleIdxFor? c | throwError "No module for {c}"
      let modName := env.header.moduleNames[i.toNat]!
      unless [`Init,`Std,`Mathlib].any (fun root => root.isPrefixOf modName) do
        throwError "Unexpected constant {c} from {modName} in the type of {decl}"
    let dependencies ← collectAxioms decl
    for c in dependencies do
      unless allowed.contains c do throwError "Unexpected dependency {c} in {decl}"
    logInfo m!"Checked {decl}, {cs.size} type constants and dependencies {dependencies}"
