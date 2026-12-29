import CriticalFK.P1651Point

/-! P1651: states, trace, panels and explored cells of a caller as functions of the key. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1651
open I01 P1641

namespace Key
/-- The map of the key with fixed marks and the zero tape. -/
def palm (v : Key) : PalmSample := ⟨v.1.1,((⟨v.1.2,ST1.cornerMarks _⟩,fun _ => 0),v.2.1)⟩
def caller (v : Key) : Option (FanCaller v.1.map) := v.2.2.1
def trace (v : Key) : List (PeelEvent v.1.map) := v.2.2.2.2.1
def child (v : Key) : Option (FanCaller v.1.map) := v.2.2.2.2.2.1
def detached (v : Key) : List (FanCaller v.1.map) := v.2.2.2.2.2.2
def state (v : Key) (j : ℕ) : Option (PeelState v.1.map) :=
  if j = 0 then v.2.2.2.1 else ((v.trace)[j-1]?).map (·.after)

def explored (v : Key) (l r : ℕ) : Set (ST1.FlagSphere v.1.map.1.val) :=
  {q | ∃ i e, l ≤ i ∧ i < r ∧ v.trace[i]? = some e ∧
    (q ∈ e.child.cell ∨ ∃ z, v.state i = some z ∧ q ∈ exposedOperation v.palm.2.1 z e)}

def ring (v : Key) (z : PeelState v.1.map) (e : PeelEvent v.1.map) : RingPanel v.1.map := facePanel v.palm.2.1 z e
def central (v : Key) : RingPanel v.1.map := centralPanel v.palm
end Key

variable (a b : S12.Address) (z : PalmSample)

theorem trace_key : (key a b z).trace = requestTrace z a := rfl

theorem state_key (j : ℕ) : (key a b z).state j = requestState z a j := by
  change (if j = 0 then requestState z a 0 else ((requestTrace z a)[j-1]?).map (·.after)) = _
  by_cases h : j = 0
  · simp [h]
  · unfold requestState requestTrace
    cases finiteCaller z a <;> simp [h]

theorem ring_key (w e) : (key a b z).ring w e = facePanel z.2.1 w e := rfl
theorem central_key : (key a b z).central = centralPanel z := rfl
theorem blue_key : palmBlue (key a b z).palm = palmBlue z := rfl

theorem exposed_key (w e) : exposedOperation (key a b z).palm.2.1 w e = exposedOperation z.2.1 w e := rfl

theorem explored_key (l r : ℕ) : (key a b z).explored l r = exploredCell z a l r := by
  unfold Key.explored exploredCell
  simp only [state_key]
  rfl

/-- The jump which a request names on a trace. -/
def jumpOf {n : ℕ+} {M : ST1.Decorated n} (tr : List (PeelEvent M)) (P : ℝ) (cutoff : ℚ) (face : Bool) (rank : ℕ) :
    Option (ℕ × PeelEvent M) := do
  let i ← ((List.range tr.length).filter fun i : ℕ =>
    match ((tr[i]?).map (fun e => e.step) : Option F14.Step) with
    | some (.bridge _ j) => !face ∧ (cutoff:ℝ)*P < j
    | some (.face _ runs) => face ∧ (cutoff:ℝ)*P < max runs.length runs.sum
    | none => false)[rank]?
  let e ← tr[i]?
  some (i,e)

theorem jump_key (P : ℝ) (ε : ℚ) (face : Bool) (rank : ℕ) :
    jumpOf (key a b z).trace P ε face rank = requestJump z a P ε face rank := rfl

theorem get_of_jump {n : ℕ+} {M : ST1.Decorated n} {tr : List (PeelEvent M)} {P : ℝ} {ε : ℚ} {face : Bool} {rank s : ℕ}
    {e : PeelEvent M} (h : jumpOf tr P ε face rank = some (s,e)) : tr[s]? = some e := by
  unfold jumpOf at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨i,-,e',h1,rfl,rfl⟩ := h
  exact h1

theorem detached_key {c : FanCaller (ST1.representative z.2.1.1.1)} (hc : finiteCaller z a = some c) {s : ℕ}
    {e : PeelEvent (ST1.representative z.2.1.1.1)} (h : (requestTrace z a)[s]? = some e) :
    (key a b z).detached[s]? = some (detachedCaller z.2.1 c e) := by
  change (((finiteCaller z a).map fun c => (callerTrace z.2.1 c).map (detachedCaller z.2.1 c)).getD [])[s]? = _
  unfold requestTrace at h
  rw [hc] at h ⊢
  simp only [Option.map_some, Option.getD_some] at h ⊢
  rw [List.getElem?_map, h]
  rfl

end CriticalFK.P1651
