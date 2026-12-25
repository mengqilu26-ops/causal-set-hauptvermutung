import Lean
import CausalRegion
import CausalSet
import CausalVolume
open Lean Elab Command
/-- every constant declared in the project's modules, with the union of all axioms used -/
elab "#audit" : command => do
  let env ← getEnv
  let mut n : Nat := 0
  let mut thms : Nat := 0
  let mut axs : NameSet := {}
  let mut declared : Array Name := #[]
  let mut odd : Array (Name × String) := #[]
  for h : i in [0:env.header.moduleNames.size] do
   let m := env.header.moduleNames[i]!
   unless (`CausalSet).isPrefixOf m || (`CausalVolume).isPrefixOf m || (`CausalRegion).isPrefixOf m do continue
   for ci in env.header.moduleData[i]!.constants do
    let c := ci.name
    n := n + 1
    if ci matches .thmInfo _ then thms := thms + 1
    if ci matches .axiomInfo _ then declared := declared.push c
    if ci matches .opaqueInfo _ then odd := odd.push (c, "opaque")
    if ci.isUnsafe then odd := odd.push (c, "unsafe")
    if ci.isPartial then odd := odd.push (c, "partial")
    for a in ← liftCoreM (collectAxioms c) do axs := axs.insert a
  logInfo m!"constants {n}, theorems {thms}\naxioms used by any of them: {axs.toList}\naxioms declared: {declared}\nodd: {odd}"
#audit
#print axioms CausalRegion.hauptvermutung_compact
#print axioms CausalRegion.dimension_eq_compact
#print axioms CausalRegion.CompactRegion.region
#print axioms CausalSet.hauptvermutung
#print axioms CausalRegion.flatRegion
