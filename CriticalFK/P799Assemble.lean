import CriticalFK.P799Boundary
import CriticalFK.P799Lists

/-! P799: assemble the child-window formula from local prefix invariants. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P799
open I01 S03 S08 S48 P490 P656 P657

def Fits {k : ℕ} (x : FiniteSample k)
    (parent : FanCaller (ST1.representative x.1.1))
    (ev : PeelEvent (ST1.representative x.1.1)) (v : Window) : Prop :=
  let c := detachedCaller x parent ev
  (c.fresh = true ↔ v = none) ∧
  (c.fresh = false → ∃ lo hi, v = some (lo,hi) ∧
    lo < hi ∧ hi ≤ ev.child.filling.1 ∧ c.sourceIndex = 0 ∧
    c.eligible.Perm ((ev.child.boundary.take hi).drop lo))

theorem event_window (hb : BridgeBoundaries) {k : ℕ} {x : FiniteSample k}
    {z a} (ha : IsPeelEvent x z a)
    (c : FanCaller (ST1.representative x.1.1)) (he : c.eligible.Nodup)
    {n : SideLengths} (hn : SidePrefix c.eligible z.frame n) :
    Fits x c a (childWindow z.frame.lengths n a.step) := by
  cases hs : a.step with
  | face s runs => simp [Fits, childWindow, detachedCaller, hs, freshCaller]
  | bridge s j =>
    have hl := ha.2.2.2.1
    rw [hs] at hl
    have hlen : z.frame.lengths.get s = (z.frame.sideList s).length := by
      cases s <;> rfl
    have hj : j ≤ (z.frame.sideList s).length := by
      have hh := (P480.step_perimeter hl).1
      rw [hlen] at hh
      omega
    have hbd := hb k x z a ha s j hs
    have hbl := bridgeList_length z.frame s hj
    have hp : a.child.filling.1 = j := by
      rw [← boundary_length a.child, hbd, hbl]
    have hx : (bridgeList z.frame s j).Nodup := by
      rw [← hbd]
      exact boundary_nodup _ (event_child_injective ha)
    obtain ⟨hc, hperm⟩ := bridge_interval he hx hj (hn s)
    rw [← hbd] at hperm
    let count := n.get s - ((z.frame.sideList s).length-j)
    have hc' : count ≤ j := hc
    have hfl : (c.eligible.filter (· ∈ a.child.boundary)).length = count := by
      rw [hperm.length_eq]
      cases s <;> simp only [List.length_drop, List.length_take, boundary_length, hp]
      all_goals dsimp [count] at *; omega
    have hempty : c.eligible.filter (· ∈ a.child.boundary) = [] ↔ count = 0 := by
      rw [← List.length_eq_zero_iff, hfl]
    by_cases hz : count = 0
    · have hzero := hempty.2 hz
      simp [Fits, childWindow, detachedCaller, hs, hlen, hzero, freshCaller,
        show n.get s - ((z.frame.sideList s).length-j) = 0 from hz]
    · have hne := mt hempty.1 hz
      have hpos : 0 < count := by omega
      simp only [Fits, childWindow, hs, hlen, show
        n.get s - ((z.frame.sideList s).length-j) ≠ 0 from hz, ite_false,
        detachedCaller, hne]
      refine ⟨by simp, fun _ => ?_⟩
      cases s with
      | left => exact ⟨j-count, j, rfl, by omega, by omega, trivial, hperm⟩
      | right => exact ⟨0, count, rfl, hpos, by omega, trivial, hperm⟩

theorem trace_windows (hb : BridgeBoundaries) (hu : UpdatedPrefixes)
    {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1))
    (he : c.eligible.Nodup) (fuel : ℕ) (z : PeelState (ST1.representative x.1.1))
    (n : SideLengths) (ho : OldBoundary c.eligible z.disk)
    (hn : SidePrefix c.eligible z.frame n) :
    ∀ i ev, (peelTrace x fuel z)[i]? = some ev →
      Fits x c ev (windowsFrom z.frame.lengths n ((peelTrace x fuel z).map (·.step)) i) := by
  induction fuel generalizing z n with
  | zero => simp [peelTrace]
  | succ fuel ih =>
    cases hs : nextPeel x z with
    | none => simp [peelTrace, hs]
    | some a =>
      have ha := nextPeel_some hs
      intro i ev hv
      cases i with
      | zero =>
        simp only [peelTrace, hs, List.getElem?_cons_zero, Option.some.injEq] at hv
        subst ev
        simp only [peelTrace, hs, List.map_cons, windowsFrom]
        exact event_window hb ha c he hn
      | succ i =>
        simp only [peelTrace, hs, List.getElem?_cons_succ] at hv
        simp only [peelTrace, hs, List.map_cons, windowsFrom, ha.2.2.2.1]
        exact ih a.after (clamp n a.after.frame.lengths) (oldBoundary_after ha ho)
          (hu k x z a ha c.eligible n ho hn) i ev hv

theorem windowGeometry_of (hi : InitialPrefixes) (hb : BridgeBoundaries)
    (hu : UpdatedPrefixes) : WindowGeometry windows := by
  intro D hD u w hw J hJ i ev hev hpos
  let x := seeded J u
  let c := startCaller J u w
  change Fits x c ev (windows w ((rootRecord w (D,u)).1,(rootRecord w (D,u)).2.1) i)
  have hc : CallerValid (x := x) c := fan_valid D J u w [] rfl
  have hnodup : c.eligible.Nodup := by
    have hh := boundary_nodup _ hc.1
    cases w with
    | none => exact hh
    | some w => exact hh.take.drop
  have ho : OldBoundary c.eligible c.disk := oldBoundary_of_subset hc.1 hc.2.1
  change (callerTrace x c)[i]? = some ev at hev
  cases ht : c.target x with
  | none => simp [callerTrace, ht] at hev
  | some t =>
    have hn := hi D hD u w hw J hJ t ht
    have hword : ((rootRecord w (D,u)).1,(rootRecord w (D,u)).2.1) =
        ((frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)).lengths,
          (routeTrace x c.disk c.sourceIndex (c.disk.boundary.idxOf t)).map (·.step)) := by
      simp only [rootRecord, hJ, callerSplit, callerSteps]
      change ((frameAt c.disk.boundary c.sourceIndex
        (c.disk.boundary.idxOf ((c.target x).getD c.active))).lengths,
          (callerTrace x c).map (·.step)) = _
      simp only [ht, Option.getD_some, callerTrace]
    rw [hword]
    simp only [callerTrace, ht] at hev
    exact trace_windows hb hu x c hnodup _ _ _ ho hn i ev hev

end CriticalFK.P799
