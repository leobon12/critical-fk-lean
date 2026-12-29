import CriticalFK.Theorem11
import CriticalFK.Theorem12

/-! The three theorems, their statements, and the axioms on which they rest. The type of each theorem must be exactly the statement named beside it,
without any hypothesis. An axiom other than `propext`, `Classical.choice` and `Quot.sound` is an error; a `sorry` anywhere below a theorem would show as `sorryAx`. -/

open Lean in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  for (thm, stmt) in [
      (``CriticalFK.theorem_1_1, ``CriticalFK.ST4.T1_1_final),
      (``CriticalFK.theorem_1_2, ``CriticalFK.ST4.T1_2),
      (``CriticalFK.corollary_1_3, ``CriticalFK.ST4.C1_3)] do
    let some (.thmInfo t) := env.find? thm | throwError "{thm} is not a theorem"
    let some (.defnInfo d) := env.find? stmt | throwError "{stmt} is not a definition"
    unless d.type == .sort .zero && d.levelParams.isEmpty && t.levelParams.isEmpty && t.type == .const stmt [] do
      throwError "{thm} is not a proof of {stmt}"
    let ax ← collectAxioms thm
    unless ax.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do throwError "{thm} uses {ax}"
    logInfo (m!"{thm} : {stmt}\n  axioms: {ax}")
    n := n + 1
  logInfo m!"{n} theorems, no axioms except propext, Classical.choice, Quot.sound"
