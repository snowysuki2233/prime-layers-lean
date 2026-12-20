import Layers

/- Scan the modules imported into Layers. This checks dependencies on axioms,
including those of private declarations. It does not discharge premises. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let originals : List Name := [`RegDefs, `CountDefs, `DirtyGen, `DirtyDefs, `EngineDefs,
    `RootDefs, `RootDecompDefs479, `RootPathMass479, `PathMassProof513]
  let mut total : Nat := 0
  let mut modules : Nat := 0
  let mut proofModules : Nat := 0
  for i in [:env.header.moduleData.size] do
    let m := env.header.moduleNames[i]!
    if (`Proofs).isPrefixOf m || originals.contains m then
      let data := env.header.moduleData[i]!
      let mut n : Nat := 0
      for name in data.constNames do
        let deps ← Lean.collectAxioms name
        for dep in deps do
          unless allowed.contains dep do
            throwError "unexpected axiom {dep} in {name} from {m}"
        n := n + 1
      if n == 0 then throwError "no declarations found in {m}"
      total := total + n
      modules := modules + 1
      if (`Proofs).isPrefixOf m then proofModules := proofModules + 1
      logInfo m!"{m}: {n} declarations"
  unless proofModules == 17 && modules == 26 do
    throwError "expected 17 Proofs modules and 9 upstream modules, saw {proofModules} and {modules-proofModules}"
  logInfo m!"OK. Checked {total} declarations across {modules} modules. Allowed: {allowed}."
