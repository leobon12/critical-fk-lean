import CriticalFK.P2064Mate
import CriticalFK.P2064Join
import CriticalFK.P2064Limit
import CriticalFK.P799Boundary

/-! P2108: one caller read twice in the darts of one source-rooted disk. The two frontiers after `i` steps have the same darts at the same occurrences (`both_read`), and the
slots of a child behind a bridge are occurrences of the frontier before the bridge (`child_slot`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2108
open S48 I01 S03 S08 P490 P506 P579 P656

/-- The state after `i` steps as a piece of the source-rooted disk. -/
theorem read_one {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c) {D : Filling}
    {r : DiskDart D.2 ≃ DiskDart c.disk.filling.2} (hr : S48.IsReroot D c.disk.filling c.sourceIndex r) {i : ℕ} (hi : i < (callerSteps x c).length) :
    ∃ y ev, P660.stateOf x c i = some y ∧ (callerTrace x c)[i]? = some ev ∧ IsPeelEvent x y ev ∧ y.Valid ∧
      runLengths (callerSplit x c) ((callerSteps x c).take i) = some y.frame.lengths ∧
      ∃ l E, ∃ ρ : DiskDart E.filling.2 ≃ DiskDart y.disk.filling.2, S48.Run D (S48.wholePiece D) (callerSplit x c) ((callerSteps x c).take i) l ∧
        l.getLast? = some E ∧ Rooted y E.filling ρ ∧ ∀ b, c.disk.dart (r (E.dart b)) = y.disk.dart (ρ b) := by
  have hi' : i < (callerTrace x c).length := by simpa [callerSteps] using hi
  cases ht : c.target x with
  | none => simp [callerTrace, ht] at hi'
  | some t =>
    let z : PeelState (ST1.representative x.1.1) := ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩
    have htr : callerTrace x c = peelTrace x (6 * (k + 1) + 1) z := by simp only [callerTrace, ht, routeTrace, z]
    have hs : callerSplit x c = z.frame.lengths := by simp only [callerSplit, ht, Option.getD_some, z]
    have hst : P660.stateOf x c i = if i = 0 then some z else ((peelTrace x (6 * (k + 1) + 1) z)[i - 1]?).map (·.after) := by
      rw [← htr]; simp only [P660.stateOf, ht, Option.getD_some, z]
    obtain ⟨y, hy⟩ : ∃ y, P660.stateOf x c i = some y := by
      unfold P660.stateOf
      split_ifs with h
      · exact ⟨_, rfl⟩
      · rw [List.getElem?_eq_getElem (by omega)]; exact ⟨_, rfl⟩
    obtain ⟨-, h2, l, E, ρ, h3, h4, h5, h6⟩ := P1172.survivor_run (x := x) i (6 * (k + 1) + 1) z (caller_initial hc ht) D (S48.wholePiece D) r
      (caller_initial_root hc ht hr) (fun b => c.disk.dart (r b)) (fun _ => rfl) y (hst.symm.trans hy)
    obtain ⟨g1, g2⟩ := P2010.state_read (x := x) i (6 * (k + 1) + 1) z (caller_initial hc ht) y (hst.symm.trans hy)
    have hev := List.getElem?_eq_getElem hi'
    refine ⟨y, _, hy, hev, h2 _ (htr ▸ hev), g1, ?_, l, E, ρ, ?_, h4, h5, h6⟩
    · rw [hs, callerSteps, htr]; exact g2
    · rw [hs, callerSteps, htr]; exact h3

/-- The occurrence `o` of a rooted frontier is a dart of the piece. -/
theorem occ_dart {k : ℕ} {x : FiniteSample k} {y : PeelState (ST1.representative x.1.1)} (hy : y.Valid) {E : Filling}
    {ρ : DiskDart E.2 ≃ DiskDart y.disk.filling.2} (h : Rooted y E ρ) {o : F14.Occurrence} (ho : o.Valid y.frame.lengths.left y.frame.lengths.right) {a}
    (ha : boundaryDart E.2 (S48.occSlot y.frame.lengths o) = some a) : sideNumber (y.disk.dart (ρ a)) = P1491.occNumber y.frame o := by
  obtain ⟨g1, g2⟩ := P2010.rim_occ y.frame ho
  have hp : E.1 = y.frame.lengths.perimeter := h.per.trans (valid_perimeter hy)
  have h7 := boundary_get_eq (atRoot y.disk E ρ) (show S48.occSlot y.frame.lengths o < E.1 by omega) ha
  rw [h.rim hy, g1] at h7
  exact (Option.some.inj h7).symm

/-- The occurrence of the frontier before a bridge at which the slot `l` of the child begins. -/
def heightOf (s : F14.Side) (n j l : ℕ) : ℕ := match s with | .left => n - l | .right => n - j + l

theorem bridge_slot (f : SlotFrame) (s : F14.Side) {j l : ℕ} (hj : j + 2 ≤ f.lengths.get s) (hl : l < j) :
    (P799.bridgeList f s j)[l]? = some (P1491.occNumber f ⟨s, heightOf s (f.lengths.get s) j l⟩) ∧
      heightOf s (f.lengths.get s) j l ≤ f.lengths.get s := by
  obtain ⟨t, c, L, R⟩ := f
  cases s
  · change j + 2 ≤ L.length at hj
    simp only [P799.bridgeList, SlotFrame.sideList, P1491.occNumber, heightOf, SlotFrame.lengths, SideLengths.get]
    refine ⟨?_, by omega⟩
    rw [List.getElem?_reverse (by simp; omega), List.getElem?_drop, show L.length - l = (L.length - 1 - l) + 1 by omega, List.getElem?_cons_succ,
      List.length_drop, show L.length - j + (L.length - (L.length - j) - 1 - l) = L.length - 1 - l by omega, List.getElem?_eq_getElem (by omega)]
    rfl
  · change j + 2 ≤ R.length at hj
    simp only [P799.bridgeList, SlotFrame.sideList, P1491.occNumber, heightOf, SlotFrame.lengths, SideLengths.get]
    refine ⟨?_, by omega⟩
    rw [List.getElem?_drop, List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
    rfl

/-- **The slots of a child behind a bridge**, in a second drawing of the same caller. -/
theorem child_slot {k k' : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c)
    {x' : FiniteSample k'} {c' : FanCaller (ST1.representative x'.1.1)} (hc' : CallerValid c') {D : Filling}
    {r : DiskDart D.2 ≃ DiskDart c.disk.filling.2} (hr : S48.IsReroot D c.disk.filling c.sourceIndex r)
    {r' : DiskDart D.2 ≃ DiskDart c'.disk.filling.2} (hr' : S48.IsReroot D c'.disk.filling c'.sourceIndex r')
    (hb : callerSplit x c = callerSplit x' c') (hw : callerSteps x c = callerSteps x' c') {i : ℕ} {ev : PeelEvent (ST1.representative x.1.1)}
    (hev : (callerTrace x c)[i]? = some ev) {s : F14.Side} {j : ℕ} (hs : ev.step = .bridge s j) :
    ∃ y, P660.stateOf x' c' i = some y ∧ runLengths (callerSplit x c) ((callerSteps x c).take i) = some y.frame.lengths ∧ ev.child.filling.1 = j ∧
      j + 2 ≤ y.frame.lengths.get s ∧ ∀ l < j, ∀ p ∈ ev.child.slotTrace l, ∃ a, p ∈ tutteSideTrace _ (c.disk.dart (r a)) ∧
        sideNumber (c'.disk.dart (r' a)) = P1491.occNumber y.frame ⟨s, heightOf s (y.frame.lengths.get s) j l⟩ := by
  have hi : i < (callerSteps x c).length := by
    have := (List.getElem?_eq_some_iff.1 hev).1
    simpa [callerSteps] using this
  obtain ⟨y₀, ev₀, a1, a2, a3, a4, a5, L, E, ρ, a6, a7, a8, a9⟩ := read_one hc hr hi
  obtain ⟨y, ev', b1, b2, b3, b4, b5, L', E', ρ', b6, b7, b8, b9⟩ := read_one hc' hr' (hw ▸ hi)
  obtain rfl : ev = ev₀ := Option.some.inj (hev.symm.trans a2)
  rw [hb, hw] at a6
  obtain rfl := P489.run_unique a6 b6
  obtain rfl : E = E' := Option.some.inj (a7.symm.trans b7)
  have hlen : y₀.frame.lengths = y.frame.lengths := by
    rw [hb, hw] at a5; exact Option.some.inj (a5.symm.trans b5)
  have hj : j + 2 ≤ y₀.frame.lengths.get s := by
    have h5 := a3.2.2.2.1
    rw [hs] at h5
    unfold lengthStep at h5
    dsimp only at h5
    by_contra hn
    rw [ite_eq_right hn] at h5
    cases h5
  have hbd := P799.bridgeBoundaries_of k x y₀ ev a3 s j hs
  have hcl : ev.child.filling.1 = j := by
    have h6 := P910.event_child a3
    rw [hs] at h6; exact h6.symm
  refine ⟨y, b1, by rw [a5, hlen], hcl, hlen ▸ hj, fun l hl p hp => ?_⟩
  obtain ⟨d, hd⟩ := P487.bd_exists ev.child.filling.2 (by omega) l
  rw [P1487.slotTrace_some hd] at hp
  have h1 := boundary_get_eq ev.child (by omega : l < ev.child.filling.1) hd
  obtain ⟨h2, h3⟩ := bridge_slot y₀.frame s hj hl
  rw [hbd, h2] at h1
  set o : F14.Occurrence := ⟨s, heightOf s (y₀.frame.lengths.get s) j l⟩ with ho
  have hv : o.Valid y₀.frame.lengths.left y₀.frame.lengths.right := by cases s <;> exact h3
  have hE : 0 < E.filling.1 := by rw [a8.per.trans (valid_perimeter a4)]; unfold SideLengths.perimeter; omega
  obtain ⟨a, ha⟩ := P487.bd_exists E.filling.2 hE (S48.occSlot y₀.frame.lengths o)
  have h4 := occ_dart a4 a8 hv ha
  have h5 : ev.child.dart d = y₀.disk.dart (ρ a) := sideNumber_injective ((Option.some.inj h1).symm.trans h4.symm)
  refine ⟨E.dart a, by rw [a9, ← h5]; exact hp, ?_⟩
  rw [b9, ← hlen]
  exact occ_dart b4 b8 (by rw [← hlen]; exact hv) (by rw [← hlen]; exact ha)

end CriticalFK.P2108
