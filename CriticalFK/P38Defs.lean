import CriticalFK.P25Statement
import CriticalFK.P38LayerSelector
import CriticalFK.S43Defs

/-! Definitions for P38. Selectors use epsilon, so their definitions do not
depend on unfinished existence theorems. Paths are stored with the
most recent child first; invalid paths are excluded from the readout. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P38

/-- Domain and physical boundary height at a vertex of the nesting tree. -/
def nodeState (U : Window) (c : ℝ) (h : Fld U) : List ℕ → Window × ℝ
  | [] => (U, c)
  | n :: s =>
    let p := nodeState U c h s
    let A := S10.twoValued p.1 p.2 (2 * S10.heightGap) (2 * S10.heightGap)
      (restrictField p.1 h)
    (S10.cell p.1 A n, A.label n)

def nodeLayer (U : Window) (c : ℝ) (h : Fld U) (s : List ℕ) : S10.Layer :=
  let p := nodeState U c h s
  S10.twoValued p.1 p.2 (2 * S10.heightGap) (2 * S10.heightGap)
    (restrictField p.1 h)

def ActiveNode (U : Window) (c : ℝ) (h : Fld U) : List ℕ → Prop
  | [] => True
  | n :: s => ActiveNode U c h s ∧
    S10.CellIndex (nodeState U c h s).1 (nodeLayer U c h s) n

/-- Each non-root active cell contributes one occurrence of its boundary.
The equivalence rules out both omitted loops and extra occurrences. -/
def IsNestedReadout (U : Window) (c : ℝ) (h : Fld U)
    (Γ : ST3.LoopCollection) : Prop :=
  ∃ e : {s : List ℕ // s ≠ [] ∧ ActiveNode U c h s} ≃ ST3.Occurrence Γ,
    ∀ s, (ST3.occurrenceLoop (e s)).trace =
      frontier (onSphere (nodeState U c h s.val).1)

def diskLaw (R : ℝ) : ProbabilityMeasure ST3.LoopCollection :=
  Classical.epsilon (S43.IsNestedCLE4In (S43.disk R))

def sphereLaw : ProbabilityMeasure ST3.LoopCollection :=
  Classical.epsilon S43.IsWholePlaneNestedCLE4

def mobiusHomeomorph (M : ST3.Mobius) : ST3.Sphere ≃ₜ ST3.Sphere :=
  Classical.epsilon (fun f => ∀ z, f z = M.action z)

end CriticalFK.P38
