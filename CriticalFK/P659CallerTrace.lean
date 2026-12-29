import CriticalFK.P659Targets

/-! P659: complete caller traces and spatial invariants of their descendants. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P659
open I01 S03 S08 S48 P656

variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l} {S : Across x y}
  {twist : Bool} {c : FanCaller (ST1.representative x.1.1)}
  {d : FanCaller (ST1.representative y.1.1)}

theorem CallerRel.trace (h : CallerRel S twist c d) (hv : CallerValid c)
    (hv' : CallerValid d) (hc : Located c.disk) (hd : Located d.disk) :
    List.Forall₂ (EventRel S twist) (callerTrace x c) (callerTrace y d) := by
  unfold callerTrace
  rw [h.target hv hv']
  cases ht : c.target x with
  | none => exact .nil
  | some t =>
    have ht' : d.target y=some (S.names t) := by rw [h.target hv hv',ht]; rfl
    have hp : 0<c.disk.boundary.length := by
      rw [boundary_length]; have := target_perimeter hv (by simp [ht]); omega
    apply traces_related S (6*(k+1)+1) (6*(l+1)+1) _ _
      (caller_initial hv ht) (caller_initial hv' ht') hc hd
    · refine ⟨h.disks,?_⟩
      dsimp only
      rw [h.disks.boundary S.number,h.source,idxOf_map_perm,frameAt_map hp]
    · exact h.blue
    · have hh := Fintype.card_le_of_injective c.disk.dart hv.1
      rw [P70.tutteSide_card] at hh
      exact Nat.lt_succ_of_le hh
    · have hh := Fintype.card_le_of_injective d.disk.dart hv'.1
      rw [P70.tutteSide_card] at hh
      exact Nat.lt_succ_of_le hh

theorem CallerRel.steps (h : CallerRel S twist c d) (hv : CallerValid c)
    (hv' : CallerValid d) (hc : Located c.disk) (hd : Located d.disk) :
    callerSteps x c=callerSteps y d :=
  forall₂_map_eq (h.trace hv hv' hc hd) _ _ (fun _ _ he => he.1)

theorem trace_located (fuel : ℕ) {z : PeelState (ST1.representative x.1.1)}
    (hz : Located z.disk) {a : PeelEvent (ST1.representative x.1.1)}
    (ha : a∈peelTrace x fuel z) : Located a.child ∧ Located a.after.disk := by
  induction fuel generalizing z with
  | zero => simp [peelTrace] at ha
  | succ fuel ih =>
    cases hn : nextPeel x z with
    | none => simp [peelTrace,hn] at ha
    | some b =>
      simp only [peelTrace,hn,List.mem_cons] at ha
      have hb := event_located hz (nextPeel_some hn)
      rcases ha with rfl | ha
      · exact hb
      · exact ih hb.2 ha

theorem caller_trace_located (hc : Located c.disk) {a : PeelEvent (ST1.representative x.1.1)}
    (ha : a∈callerTrace x c) : Located a.child ∧ Located a.after.disk := by
  unfold callerTrace at ha
  cases ht : c.target x with
  | none => simp [ht] at ha
  | some t => rw [ht] at ha; exact trace_located _ hc ha

theorem detached_located (hc : Located c.disk) {a : PeelEvent (ST1.representative x.1.1)}
    (ha : a∈callerTrace x c) : Located (detachedCaller x c a).disk := by
  have hh := (caller_trace_located hc ha).1
  unfold detachedCaller
  cases a.step
  · dsimp only; split_ifs <;> exact hh
  · exact hh

theorem terminal_located (hc : Located c.disk) {e : FanCaller (ST1.representative x.1.1)}
    (he : terminalCaller x c=some e) : Located e.disk := by
  unfold terminalCaller at he
  cases ht : c.target x with
  | none => simp [ht] at he
  | some t =>
    simp only [ht,bind,Option.bind] at he
    cases hl : (callerTrace x c).getLast? with
    | none =>
      simp only [hl,Option.map_none,Option.getD_none] at he
      split_ifs at he; cases he; exact hc
    | some a =>
      simp only [hl,Option.map_some,Option.getD_some] at he
      split_ifs at he; cases he
      exact (caller_trace_located hc (last_event hl)).2

theorem child_located (hc : Located c.disk) {e : FanCaller (ST1.representative x.1.1)}
    (he : e∈callerChildren x c) : Located e.disk := by
  simp only [callerChildren,List.mem_mergeSort,List.mem_append,List.mem_map,
    Option.mem_toList] at he
  rcases he with ⟨a,ha,rfl⟩ | he
  · exact detached_located hc ha
  · exact terminal_located hc he

#print axioms CallerRel.steps
end CriticalFK.P659
