import CriticalFK.P1734Read
import CriticalFK.P1734Halt
import CriticalFK.P955Geometry

/-! P1734: the replacement of the survivor of a stopped route. The new disk has the same profile at the active slot (a bridge at the same place, or a ring
of degree 1 with the same coin), so the route which stopped there stops there again. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1734
open S03 P480 S48 I01 P656 P1158

/-- The loop beside the boundary slot `j` of the disk (0 beside a dart which is not crossed). -/
def slotKey {x : PalmSample} (D : ED x) (j : ℕ) : ℕ :=
  ((boundaryDart D.filling.2 j).map fun a => P659.sideLoop (ST1.representative x.2.1.1.1) (D.dart (diskNext _ (diskFlip _ a)))).getD 0

/-- The two disks have the same profile at the slot `j`; at a ring of degree 1 the coins agree. -/
def SameProf (x x' : PalmSample) (D : ED x) (D' : ED x') (j : ℕ) : Prop :=
  ∃ τ, rr j D.filling ∈ Prof τ ∧ rr j D'.filling ∈ Prof τ ∧
    (τ = none → loopSign x.2.1.2 (slotKey D j) = loopSign x'.2.1.2 (slotKey D' j))

/-- The disk and the active slot where the route of the caller stops. -/
def lastDisk {x : PalmSample} (c : FC x) : ED x := ((callerTrace x.2.1 c).getLast?.map (·.after.disk)).getD c.disk
def lastSlot {x : PalmSample} (c : FC x) : ℕ :=
  (lastDisk c).boundary.idxOf (((callerTrace x.2.1 c).getLast?.map (·.after.frame.active)).getD c.active)

/-- The disk D is the disk where the route of a caller at or below `c` stops, with active slot `j`. -/
def StopBelow {x : PalmSample} (D : ED x) (j : ℕ) (c : FC x) : Prop :=
  ∃ a g, descendCaller x.2.1 c a = some g ∧ (g.target x.2.1).isSome ∧ core (lastDisk g) = core D ∧ lastSlot g = j

/-- Corresponding routes, if D is a last disk at or below the caller. -/
def StopRoute : Prop :=
  ∀ (x x' : PalmSample) (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop) (j : ℕ),
    Outside x x' D D' ρ → Tape x x' ρ → SameProf x x' D D' j → ∀ (c : FC x) (c' : FC x'),
      CallerValid c → CallerValid c' → P659.Located c.disk → P659.Located c'.disk → CallerLift D D' ρ c c' → StopBelow D j c →
        List.Forall₂ (EventLift D D' ρ) (callerTrace x.2.1 c) (callerTrace x'.2.1 c')

/-- The two fans correspond outside of the survivor at `l`. -/
def StopFan : Prop :=
  ∀ (l : S12.Address) (x x' : PalmSample) (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop) (d : FC x),
    Outside x x' D D' ρ → Tape x x' ρ → finiteCaller x l = some d → core d.disk = core D → l ≠ [] → l ≠ [0] → ¬ Cut x l →
    SameProf x x' D D' d.sourceIndex → Lifts l x x' D D' ρ ∧ ¬ Cut x' l

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop}

/-- Beside a ring of degree 1 there is a loop of the disk. -/
theorem slot_loop (hD : P659.Located D) (hp : 2 ≤ D.filling.1) {j : ℕ} (hj : j < D.filling.1) (h : rr j D.filling ∈ Prof none) :
    ∃ t, slotKey D j = physicalLoopKey (ST1.representative x.2.1.1.1) t ∧ ∃ a, D.dart a = .inl t := by
  obtain ⟨C, E, h1, e, he⟩ := h
  have h1 : E.1 + 1 = D.filling.1 := h1
  obtain ⟨r, hr⟩ : ∃ r, IsReroot (rr j D.filling) D.filling j r := P651.reroot_spec D.filling.2 j
  have H := P490.run_RW C.2 E.2 .left (runs := [C.1]) one_pos (by simp) (by simp only [List.length_singleton]; omega)
  obtain ⟨i, -, -, hn⟩ := H.next_flipRoot
  have h2 : boundaryDart D.filling.2 j = some (r (e (.inl (.inr false)))) := by
    have h3 := hr.2.2.2.2 0 (by change 0 < D.filling.1; omega)
    rw [he.2.2.2 0 (by change 0 < D.filling.1; omega), Nat.zero_add, Nat.mod_eq_of_lt hj] at h3
    exact h3.symm
  have h4 : diskNext D.filling.2 (diskFlip D.filling.2 (r (e (.inl (.inr false))))) = r (e (.inr (i, true))) := by
    rw [← hr.2.1, ← hr.2.2.1, ← he.1, ← he.2.1]
    change r (e (faceNext _ _ _ (.inl (.inr true)))) = _
    rw [hn]
  obtain ⟨t, ht⟩ := (hD.cross (r (e (.inr (i, true))))).1 ((hr.2.2.2.1 _).1 ((he.2.2.1 _).1 trivial))
  refine ⟨t, ?_, _, ht⟩
  unfold slotKey
  rw [h2, Option.map_some, Option.getD_some, h4, ht]
  rfl

/-- The loop of an outer dart is not the loop beside the ring. -/
theorem slot_inner (h : Outside x x' D D' ρ) (hp : 2 ≤ D.filling.1) {j : ℕ} (hj : j < D.filling.1) (hq : rr j D.filling ∈ Prof none) {s s'}
    (hs : ρ (.inl s) (.inl s')) : physicalLoopKey (ST1.representative x.2.1.1.1) s ≠ slotKey D j := by
  intro he
  obtain ⟨t, h1, a, ha⟩ := slot_loop h.located hp hj hq
  obtain ⟨b, hb⟩ := P955.loop_closed h.located ⟨a, ha⟩ (h1.symm.trans he.symm)
  exact (h.left _).1 ⟨_, hs⟩ ⟨b, hb, fun hs => hs.uncrossed ((h.located.cross b).2 ⟨s, hb⟩)⟩

end CriticalFK.P1734
