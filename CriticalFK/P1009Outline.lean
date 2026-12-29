import CriticalFK.P889Plan

/-! Two proof obligations for disk transport: interiors, then occurrence counts. -/
set_option autoImplicit false
noncomputable section
open Set IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P1009
open S49 ST3 P719 P889

def InteriorTransport : Prop := ∀ (y z : Core) (f : ℂ → ℂ),
  DiskMap f → DiskLoops y.2 → DiskLoops z.2 →
  ∀ e : Occurrence z.2 ↪ Occurrence y.2, Matches y.2 z.2 f e →
  ∀ j, Eligible y (e j) → Eligible z j ∧
    f '' inside (occurrenceLoop j) = inside (occurrenceLoop (e j))

def DepthComparison : Prop := ∀ (y z : Core) (f : ℂ → ℂ),
  DiskMap f → DiskLoops y.2 → DiskLoops z.2 →
  ∀ e : Occurrence z.2 ↪ Occurrence y.2, Matches y.2 z.2 f e →
  ∀ j, Eligible y (e j) →
    depth z.2 (occurrenceLoop j) ≤ depth y.2 (occurrenceLoop (e j)) ∧
    ((∃ i, Eligible y i ∧ Boundary f (occurrenceLoop i)) →
      depth z.2 (occurrenceLoop j) < depth y.2 (occurrenceLoop (e j)))

theorem Gap3_outline (ht : InteriorTransport) (hd : DepthComparison) : P889.Gap3 := by
  intro y z f hf hy hz e he j hj
  obtain ⟨hj', hi⟩ := ht y z f hf hy hz e he j hj
  obtain ⟨hle, hlt⟩ := hd y z f hf hy hz e he j hj
  exact ⟨hj', hle, hlt, hi⟩

end CriticalFK.P1009
