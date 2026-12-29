import CriticalFK.P799Assemble

/-! P799: the two independent remaining list invariants for P657.Gap2. -/
noncomputable section
namespace CriticalFK.P799

/-- Initialize the eligible prefixes in the two side lists of `frameAt`.
For a fresh caller both prefixes are whole side lists; for an inherited
window, use `P656.target_spec` and `P656.caller_initial` to put the target
inside the window. Unfold `frameAt` at source zero and use nodup to identify
membership of the boundary slice by its index. The exact proposition is
`InitialPrefixes` in P799Defs. -/
def Gap1 : Prop := InitialPrefixes

/-- Preserve eligible prefixes through one valid slot update.
Unfold `P160.bridge_eq` and `P160.face_eq`; use `P799.Prefix.take` and
`P799.Prefix.append` from P799Lists. For replacement entries, `P659.event_sub`
puts their darts in the old disk, and `OldBoundary` would make any eligible
entry an old boundary slot, contradicting the event's replacement condition.
Exact proposition: `UpdatedPrefixes` in P799Defs. This is independent of initialization and of the already proved bridge geometry. -/
def Gap2 : Prop := UpdatedPrefixes

-- Both extreme inherited windows leave only the target on the indicated side.
example : windows (some (0,2)) (⟨0,4⟩, [.bridge .right 2]) 0 = none := by decide
example : windows (some (5,6)) (⟨4,0⟩, [.bridge .left 2]) 0 = none := by decide
-- Perimeter-one children and partially inherited children after face growth.
example : windows none (⟨3,0⟩, [.bridge .left 1]) 0 = some (0,1) := by decide
example : windows none
    (⟨4,4⟩, [.face .left [0,0,0,0], .bridge .left 3]) 1 = some (2,3) := by decide
example : windows none
    (⟨4,4⟩, [.face .right [0,0,0,0], .bridge .right 3]) 1 = some (0,1) := by decide

theorem Gap2_plan (h1 : Gap1) (h2 : Gap2) : CriticalFK.P657.Gap2 := by
  exact ⟨windows, windowGeometry_of h1 bridgeBoundaries_of h2⟩

end CriticalFK.P799

#print axioms CriticalFK.P799.bridgeBoundaries_of
#print axioms CriticalFK.P799.bridge_interval
#print axioms CriticalFK.P799.Gap2_plan
