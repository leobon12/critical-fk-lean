import CriticalFK.P875Counts
import CriticalFK.P799Boundary
import CriticalFK.P1230Slots
import CriticalFK.P872Disk

/-! P876: the slot lists of a requested bridge. The last detached slot is in the detached
disk, the slot behind the new active slot is not; so the weight `+1, -1` on these two slots has
bridge count 1. No probability. -/
noncomputable section
open Set CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P876
open I01 P875

/-- The event of a trace is a peeling step of the state which is stored in front of it. -/
theorem peelTrace_state {k : ℕ} (x : FiniteSample k) (fuel : ℕ) :
    ∀ (z : PeelState (ST1.representative x.1.1)) (l : ℕ) (e z'),
      (peelTrace x fuel z)[l]? = some e → P872.before z (peelTrace x fuel z) l = some z' →
      IsPeelEvent x z' e := by
  induction fuel with
  | zero => intro z l e z' h; simp [peelTrace] at h
  | succ fuel ih =>
    intro z l e z' h hb
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn] at h
    | some a =>
      have ht : peelTrace x (fuel+1) z = a :: peelTrace x fuel a.after := by
        simp only [peelTrace, hn]
      rw [ht] at h hb
      cases l with
      | zero =>
        obtain rfl : a = e := by simpa using h
        obtain rfl : z = z' := by simpa [P872.before] using hb
        exact P656.nextPeel_some hn
      | succ l =>
        refine ih a.after l e z' (by simpa using h) ?_
        cases l with
        | zero => simpa [P872.before] using hb
        | succ l => simpa [P872.before] using hb

theorem mosaic_event {x : PalmSample} {a : S12.Address} {l : ℕ} {z e}
    (hz : mosaicState x a l = some z) (he : (mosaicTrace x a)[l]? = some e) :
    IsPeelEvent x.2.1 z e := by
  unfold mosaicState at hz
  unfold mosaicTrace at he
  cases hc : mosaicCaller x a with
  | none => simp [hc] at he
  | some c =>
    simp only [hc, Option.map_some, Option.getD_some] at he
    simp only [hc, Option.bind_eq_bind, Option.bind_some] at hz
    cases ht : c.target x.2.1 with
    | none => simp [callerTrace, ht] at he
    | some t =>
      have e1 : callerTrace x.2.1 c = peelTrace x.2.1 (6 * (x.1+1) + 1) (P872.start x.2.1 c) := by
        simp [callerTrace, ht, routeTrace, P872.start]
      have hb : P872.before (P872.start x.2.1 c) (callerTrace x.2.1 c) l = some z := by
        unfold P872.before
        exact hz
      rw [e1] at he hb
      exact peelTrace_state x.2.1 _ _ l e z he hb

/-- What a valid requested bridge contains. -/
theorem bridge_piece {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {n : ℕ}
    {a : S12.Address} {ε : ℚ} (hn : (mosaicRequests h)[n]? = some (.bridge a ε))
    (hv : ∀ p ∈ finiteMosaicPieces x P h m, p.Valid P (mosaicRequests h) m) :
    ∃ p z e s j, (finiteMosaicPieces x P h m)[n]? = some p ∧ p.before = some z ∧
      p.events = [e] ∧ e.step = .bridge s j ∧ IsPeelEvent x.2.1 z e := by
  have hp : (finiteMosaicPieces x P h m)[n]? =
      some (readMosaicPiece x P (mosaicRequests h) m n (.bridge a ε)) := by
    simp [finiteMosaicPieces, List.getElem?_zipIdx, hn]
  have hV := hv _ (List.mem_of_getElem? hp)
  cases hj : mosaicJump x a P ε false (m.2[n]?.getD 0) with
  | none =>
    have := hV.2.1
    simp [readMosaicPiece, MosaicRequest.address, hj] at this
  | some q =>
    obtain ⟨l, e⟩ := q
    have hb : (readMosaicPiece x P (mosaicRequests h) m n (.bridge a ε)).before =
        mosaicState x a l := by simp [readMosaicPiece, MosaicRequest.address, hj]
    have hev : (readMosaicPiece x P (mosaicRequests h) m n (.bridge a ε)).events = [e] := by
      simp [readMosaicPiece, MosaicRequest.address, hj]
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hV.2.1
    unfold mosaicJump at hj
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hj
    obtain ⟨i, hi, e', he, rfl, rfl⟩ := hj
    have hm := (List.mem_filter.mp (List.mem_of_getElem? hi)).2
    rw [he] at hm
    cases hs : e'.step with
    | bridge s j => exact ⟨_, z, e', s, j, hp, hz, hev, hs, mosaic_event (hb.symm.trans hz) he⟩
    | face s v => simp [hs] at hm

/-- Slot lists: the detached disk carries the last `j` slots of the chosen side. -/
theorem child_mem {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e}
    (h : IsPeelEvent x z e) {s : F14.Side} {j : ℕ} (hs : e.step = .bridge s j) (u : ℕ) :
    u ∈ e.child.boundary ↔
      ∃ m, (z.frame.sideList s).length - j ≤ m ∧ (z.frame.sideList s)[m]? = some u := by
  rw [P799.bridgeBoundaries_of k x z e h s j hs, P1230.mem_bridgeList]

theorem child_nodup {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e}
    (h : IsPeelEvent x z e) : e.child.boundary.Nodup :=
  P656.boundary_nodup _ (P656.event_child_injective h)

theorem total_single (l : List ℕ) (a : ℕ) (t : ℤ) :
    total l (Finsupp.single a t) = l.count a * t := by
  rw [total_apply]
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.count_cons, Finsupp.single_apply]
    by_cases hb : b = a
    · subst hb; simp; ring
    · simp [hb, Ne.symm hb]

/-- `+1` on a detached slot, `-1` on a slot of the same side in front of the detached ones.
Not at fixed positions: after a RIGHT bridge the detached slot next to the pinch is the root of
the detached disk (`root_right`), hence `P875.Marked`, and a balanced weight must avoid it. -/
theorem pair_count {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e}
    (h : IsPeelEvent x z e) {s : F14.Side} {j : ℕ} (hs : e.step = .bridge s j) {a b u v : ℕ}
    (hu : (z.frame.sideList s).length - j ≤ u) (ha : (z.frame.sideList s)[u]? = some a)
    (hv : v < (z.frame.sideList s).length - j) (hb : (z.frame.sideList s)[v]? = some b) :
    total e.child.boundary (Finsupp.single a 1 - Finsupp.single b 1) = 1 := by
  have h1 : a ∈ e.child.boundary := (child_mem h hs a).2 ⟨_, hu, ha⟩
  have h2 : b ∉ e.child.boundary := fun hh => by
    obtain ⟨m, hm, hmb⟩ := (child_mem h hs b).1 hh
    have := (P1230.sides_disjoint h.1.2.1 hb hmb).2
    omega
  rw [map_sub, total_single, total_single, List.count_eq_one_of_mem (child_nodup h) h1,
    List.count_eq_zero_of_not_mem h2]
  simp

/-- The slot next to the pinch is the root of the disk which a right bridge detaches. -/
theorem root_right {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e}
    (h : IsPeelEvent x z e) {j : ℕ} (hs : e.step = .bridge .right j) :
    e.child.boundary[0]? = z.frame.right[z.frame.right.length - j]? := by
  rw [P799.bridgeBoundaries_of k x z e h .right j hs]
  simp [P799.bridgeList, S08.SlotFrame.sideList]

#print axioms bridge_piece
#print axioms pair_count

end CriticalFK.P876
