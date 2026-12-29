import CriticalFK.S11DefsPortions
import CriticalFK.S10DefsFans

/-! Callers and source-independent local cell patterns (p. 101).
S10 owns the field, two-valued sets and canonical half-layer recursion.
All operations below are restrictions/readouts of those definitions. -/
noncomputable section
open Set MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.S11

structure FanState (E : Type*) where
  source : Option E
  untouched : List (TargetInterval E)
  drawn : List DirectedPortion
  discoveredPositive : Finset ℕ

def emptyFanState (E : Type*) : FanState E := ⟨none, [], [], ∅⟩

/-- Full canonical identity before any source or target is chosen. This key
may retain the remote disk. Its RESTRICTION below never retains the address. -/
structure UnroutedCaller where
  root : S10.HalfNode
  address : HierarchyAddress
  kind : Fin 3
  interiorSide : Bool
  depth : ℕ

def UnroutedCaller.node (C : UnroutedCaller) : S10.HalfNode :=
  S10.sweepNode C.root.domain C.root.mean C.root.field C.address

structure Caller (E : Type*) where
  canonical : UnroutedCaller
  state : FanState E

def Caller.key {E : Type*} (C : Caller E) : UnroutedCaller := C.canonical

/-- First two stages; their closed trace includes the true rim. -/
def stageTrace (C : UnroutedCaller) (k : Fin 2) : Set ℂ :=
  S10.drawnHalfLayers C.node.domain C.node.mean C.node.field (k.val + 1)

/-- Relative physical scalar mean on the remaining stage component. Invalid
points return zero. The second stage uses the S10 component's own mean. -/
def stageMean (C : UnroutedCaller) (k : Fin 2) (z : ℂ) : ℝ :=
  let N := C.node
  let A := S10.halfLayer N.domain N.mean N.field
  if k.val = 0 then S10.layerMean N.domain A z - N.mean * S10.heightGap
  else let j := S10.cellIndexAt N.domain A z
    let V := S10.cell N.domain A j
    let B := S10.halfLayer V (A.label j / S10.heightGap) (restrictField V N.field)
    S10.layerMean V B z - N.mean * S10.heightGap

/-- Local labels are indexed by the first rational point in each LOCAL
component. Remote global component enumeration is deliberately discarded. -/
def localLayer (C : UnroutedCaller) (U : Window) (k : Fin 2) : S10.Layer :=
  ⟨⟨closure (stageTrace C k ∩ points U), isClosed_closure⟩,
    fun n => if S10.rationalPoint n ∈ (points U ∩ points C.node.domain) \ stageTrace C k
      then stageMean C k (S10.rationalPoint n) else 0⟩

def componentGrouping (C : UnroutedCaller) (U : Window)
    (k : Fin 2) (i j : ℕ) : Bool :=
  decide (S10.rationalPoint i ∈ points U \ stageTrace C k ∧
    S10.rationalPoint j ∈ points U \ stageTrace C k ∧
    S10.rationalPoint j ∈ connectedComponentIn
      (points C.node.domain \ stageTrace C k) (S10.rationalPoint i))

/-- Exact local sets plus finite/countable occurrence codes, never the entire
remote caller. A separate depth origin is allowed in EACH shield chart. -/
abbrev DepthOrigins := List (Window × ℤ)

/-- Unused charts carry no depth label. Used charts have independent even
origins; a finite common chart family covers the observation set. -/
def ValidDepthOrigins (K : Set ℂ) (U : Window) (origins : ℕ → DepthOrigins) : Prop :=
  ∃ charts : List Window, (∀ B ∈ charts, closure (points B) ⊆ points U) ∧
    K ⊆ ⋃ B ∈ charts, points B ∧
    ∀ s, (origins s).map Prod.fst = charts ∧ ∀ e ∈ origins s, Even e.2

structure CellPattern where
  domain : Window
  rim : S10.Layer
  layers : Fin 2 → S10.Layer
  grouping : Fin 2 → ℕ → ℕ → Bool
  side : Bool
  kind : Fin 3
  relativeDepth : List (Option ℤ)

instance : MeasurableSpace CellPattern :=
  MeasurableSpace.comap (fun p : CellPattern =>
    (p.domain, p.rim, p.layers, p.grouping, p.side, p.kind, p.relativeDepth)) inferInstance

def restrictCaller (C : UnroutedCaller) (U : Window)
    (origins : DepthOrigins) : CellPattern where
  domain := win (points C.node.domain ∩ points U)
  rim := ⟨⟨closure (frontier (points C.node.domain) ∩ points U), isClosed_closure⟩,
    fun _ => 0⟩
  layers := localLayer C U
  grouping := componentGrouping C U
  side := C.interiorSide
  kind := C.kind
  relativeDepth := origins.map fun e =>
    if ((frontier (points C.node.domain) ∪ stageTrace C 0 ∪ stageTrace C 1) ∩
      points e.1).Nonempty ∧ (points C.node.domain ∩ points e.1).Nonempty
    then some ((C.depth : ℤ) - e.2) else none

/-- Crossing alone is insufficient: a local rim/layer operation is required.
Pure remote-only covering ancestors therefore do not qualify. -/
def CrossingCaller (C : UnroutedCaller) (inner outer : Set ℂ) : Prop :=
  ((frontier (points C.node.domain) ∪ stageTrace C 0 ∪ stageTrace C 1) ∩ inner).Nonempty ∧
  (points C.node.domain ∩ inner).Nonempty ∧ ¬ closure (points C.node.domain) ⊆ outer

def InternalCaller (C : UnroutedCaller) (U : Set ℂ) : Prop :=
  closure (points C.node.domain) ⊆ U

def SameInternalHierarchy (C D : UnroutedCaller) : Prop :=
  C.node.domain = D.node.domain ∧ C.node.mean = D.node.mean ∧
  ∀ a : List ℕ,
    let N := S10.sweepNode C.node.domain C.node.mean C.node.field a
    let M := S10.sweepNode D.node.domain D.node.mean D.node.field a
    N.domain = M.domain ∧ N.mean = M.mean ∧ N.present = M.present ∧ N.active = M.active

example (E : Type*) : (emptyFanState E).source = none := rfl
example {E : Type*} (C : UnroutedCaller) (s t : FanState E) :
    (Caller.mk C s).key = (Caller.mk C t).key := rfl
example (C : UnroutedCaller) (U : Window) :
    (restrictCaller C U []).relativeDepth = [] := rfl
example (C : UnroutedCaller) : SameInternalHierarchy C C :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

end CriticalFK.S11
