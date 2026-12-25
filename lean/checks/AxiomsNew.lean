import Recheck
import Lean
open Lean
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut thms : Nat := 0
  let mut axs : NameSet := {}
  let mut bad : Array Name := #[]
  for (mn, md) in env.header.moduleNames.zip env.header.moduleData do
    if mn.getRoot == `Recheck then
      for c in md.constNames do
        n := n + 1
        match env.find? c with
        | some (.thmInfo _) => thms := thms + 1
        | some (.axiomInfo _) => bad := bad.push c
        | some (.opaqueInfo _) => bad := bad.push c
        | _ => pure ()
        for a in ← collectAxioms c do axs := axs.insert a
  logInfo m!"{n} constants, {thms} theorems, axioms {axs.toList}, declared axioms/opaque {bad}"
#print axioms Recheck.dsRegion
#print axioms Recheck.dS_vs_flat
#print axioms Recheck.dS_curved
#print axioms Recheck.theorem_1_8
