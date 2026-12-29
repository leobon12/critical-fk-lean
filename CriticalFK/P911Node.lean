import CriticalFK.P656Assemble
import CriticalFK.P656Initial
import CriticalFK.P658Data
import CriticalFK.P913Disjoint
import CriticalFK.P910Walk
import CriticalFK.P492RunDarts

/-! P911: the pieces of a node may be chosen so that the detached disks of the caller are these pieces, with the identity
as identification of the darts; and the child of a matched rank is the detached disk of the matched step. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P911
open I01 S03 S08 S48 P656

variable {k : ℕ} {x : FiniteSample k}

/-- Trace and list of pieces agree, with equal fillings and equal darts. -/
def Fit {D : Filling} (f : DiskDart D.2 → TutteSide (ST1.representative x.1.1))
    (tr : List (PeelEvent (ST1.representative x.1.1))) (l : List (Piece D)) : Prop :=
  ∀ (i : ℕ) (a : PeelEvent (ST1.representative x.1.1)), tr[i]? = some a →
    ∃ g : DiskDart a.child.filling.2 → DiskDart D.2, l[i]? = some ⟨a.child.filling, g⟩ ∧ ∀ b, f (g b) = a.child.dart b

theorem fit_run (fuel : ℕ) :
    ∀ (z : PeelState (ST1.representative x.1.1)), z.Valid →
    ∀ (D : Filling) (T : Piece D) (r : DiskDart T.filling.2 ≃ DiskDart z.disk.filling.2),
    Rooted z T.filling r →
    ∀ f : DiskDart D.2 → TutteSide (ST1.representative x.1.1),
    (∀ b, f (T.dart b) = z.disk.dart (r b)) →
    ∃ l, Run D T z.frame.lengths ((peelTrace x fuel z).map (·.step)) l ∧ Fit f (peelTrace x fuel z) l := by
  induction fuel with
  | zero =>
    intro z hz D T r hr f he
    exact ⟨[T], Run.stop T _ (hr.per.trans (valid_perimeter hz)), fun i a ha => by simp [peelTrace] at ha⟩
  | succ fuel ih =>
    intro z hz D T r hr f he
    have hp : T.filling.1 = z.frame.lengths.perimeter := hr.per.trans (valid_perimeter hz)
    cases hn : nextPeel x z with
    | none =>
      refine ⟨[T], ?_, fun i a ha => by simp [peelTrace, hn] at ha⟩
      simpa only [peelTrace, hn, List.map_nil] using Run.stop T z.frame.lengths hp
    | some a =>
      have ha := nextPeel_some hn
      obtain ⟨L⟩ := event_lift hr ha
      let C : Piece T.filling := ⟨a.child.filling, L.childMap⟩
      let R : Piece T.filling := ⟨L.filling, L.restMap⟩
      have hA : P480.FAttach T.filling a.step C.filling R.filling := ⟨C, R, rfl, rfl, L.attach⟩
      have hrest : ∀ b, f ((T.under R).dart b) = a.after.disk.dart (L.rootMap b) := fun b =>
        (he (L.restMap b)).trans (L.rest_eq b)
      obtain ⟨l, hrun, hmatch⟩ := ih a.after ha.2.1 D (T.under R) L.rootMap L.rooted f hrest
      refine ⟨T.under C :: l, ?_, ?_⟩
      · simpa only [peelTrace, hn, List.map_cons] using
          Run.step T z.frame.lengths a.after.frame.lengths a.step
            ((peelTrace x fuel a.after).map (·.step)) l C R hp ha.2.2.2.1 hA.child L.attach hrun
      · intro i ev hev
        cases i with
        | zero =>
          simp only [peelTrace, hn, List.getElem?_cons_zero, Option.some.injEq] at hev
          subst ev
          exact ⟨T.dart ∘ L.childMap, rfl, fun b => (he (L.childMap b)).trans (L.child_eq b)⟩
        | succ i =>
          simp only [peelTrace, hn, List.getElem?_cons_succ] at hev
          exact hmatch i ev hev

/-- The pieces of an exploration of a caller can be replaced by fitting ones. -/
theorem fit_pieces {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c) {E : FDisk}
    {r : DiskDart E.1.2 ≃ DiskDart c.disk.filling.2} (hr : IsReroot E.1 c.disk.filling c.sourceIndex r)
    {l₀ : List (Piece E.1)} (h : Explores E (callerSplit x c) (callerSteps x c) l₀) :
    ∃ l, Explores E (callerSplit x c) (callerSteps x c) l ∧ Fit (fun b => c.disk.dart (r b)) (callerTrace x c) l := by
  cases ht : c.target x with
  | none => exact ⟨l₀, h, fun i a ha => by simp [callerTrace, ht] at ha⟩
  | some t =>
    let z : PeelState (ST1.representative x.1.1) :=
      ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩
    obtain ⟨l, h1, h2⟩ := fit_run (x := x) (6 * (k + 1) + 1) z (caller_initial hc ht) E.1 (wholePiece E.1) r
      (caller_initial_root hc ht hr) (fun b => c.disk.dart (r b)) (fun _ => rfl)
    have htr : callerTrace x c = peelTrace x (6 * (k + 1) + 1) z := by simp only [callerTrace, ht, routeTrace, z]
    have hs : callerSplit x c = z.frame.lengths := by simp only [callerSplit, ht, Option.getD_some, z]
    refine ⟨l, ⟨h.1, h.2.1, ?_, h.2.2.2⟩, htr ▸ h2⟩
    rw [hs, callerSteps, htr]
    exact h1

/-- Two pieces of a run with a common dart have the same number. -/
theorem same_index {E : FDisk} {b w l} (h : Explores E b w l) {i j : ℕ} {P Q : Piece E.1} (hi : l[i]? = some P)
    (hj : l[j]? = some Q) {u : DiskDart P.filling.2} {v : DiskDart Q.filling.2} (he : P.dart u = Q.dart v) : i = j := by
  by_contra hn
  exact Set.disjoint_left.1 (P492.run_disjoint h.2.2.1 (P492.whole_dartEmbedding _) i j P Q hi hj hn) ⟨u, rfl⟩ ⟨v, he.symm⟩

/-- A child with the darts of a detached disk is this detached disk. -/
theorem child_detached {c d : FanCaller (ST1.representative x.1.1)} {i : ℕ} (hd : (callerChildren x c)[i]? = some d)
    {ev} (he : ev ∈ callerTrace x c) {u : DiskDart d.disk.filling.2} {v : DiskDart ev.child.filling.2}
    (huv : d.disk.dart u = ev.child.dart v) : d = detachedCaller x c ev := by
  have hm : detachedCaller x c ev ∈ callerChildren x c := by
    rw [callerChildren, List.mem_mergeSort]
    exact List.mem_append_left _ (List.mem_map_of_mem he)
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hm
  by_cases hij : i = j
  · subst j; exact Option.some.inj (hd.symm.trans hj)
  · have h := P913.children_apart hij hd hj
    have h2 : ∃ v', (detachedCaller x c ev).disk.dart v' = d.disk.dart u := by
      rw [P910.detached_disk]; exact ⟨v, huv.symm⟩
    exact (Set.disjoint_left.1 h ⟨u, rfl⟩ h2).elim

theorem detached_source (c : FanCaller (ST1.representative x.1.1)) (ev) :
    (detachedCaller x c ev).fresh = false → (detachedCaller x c ev).sourceIndex = 0 := by
  unfold detachedCaller
  split
  · intro h; simp [freshCaller] at h
  · dsimp only
    split_ifs
    · intro h; simp [freshCaller] at h
    · intro _; rfl

#print axioms fit_pieces
#print axioms child_detached
end CriticalFK.P911
