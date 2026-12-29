import CriticalFK.P656EventPlaced

/-! P656: the geometry invariant at all caller addresses. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P656
open I01 S03 S08 S48

variable {k : ℕ} {x : FiniteSample k}

theorem detached_placed {c : FanCaller (ST1.representative x.1.1)}
    (hc : Placed c.disk) {a} (ha : a ∈ callerTrace x c) :
    Placed (detachedCaller x c a).disk := by
  have h := (caller_trace_placed hc ha).1
  unfold detachedCaller
  cases a.step
  · dsimp only
    split_ifs <;> exact h
  · exact h

theorem terminal_placed {c d : FanCaller (ST1.representative x.1.1)}
    (hc : Placed c.disk) (hd : terminalCaller x c = some d) : Placed d.disk := by
  unfold terminalCaller at hd
  cases ht : c.target x with
  | none => simp [ht] at hd
  | some t =>
    simp only [ht,bind,Option.bind] at hd
    cases hl : (callerTrace x c).getLast? with
    | none =>
      simp only [hl,Option.map_none,Option.getD_none] at hd
      split_ifs at hd
      cases hd
      exact hc
    | some a =>
      simp only [hl,Option.map_some,Option.getD_some] at hd
      split_ifs at hd
      cases hd
      exact (caller_trace_placed hc (last_event hl)).2

theorem child_placed {c d : FanCaller (ST1.representative x.1.1)}
    (hc : Placed c.disk) (hd : d ∈ callerChildren x c) : Placed d.disk := by
  simp only [callerChildren,List.mem_mergeSort,List.mem_append,List.mem_map,Option.mem_toList] at hd
  rcases hd with ⟨a,ha,rfl⟩ | hd
  · exact detached_placed hc ha
  · exact terminal_placed hc hd

theorem descend_placed {c d : FanCaller (ST1.representative x.1.1)} (a : List ℕ)
    (hc : Placed c.disk) (hd : descendCaller x c a = some d) : Placed d.disk := by
  induction a generalizing c with
  | nil => cases hd; exact hc
  | cons i a ih =>
    simp only [descendCaller,Option.bind_eq_some_iff] at hd
    obtain ⟨e,he,hd⟩ := hd
    exact ih (child_placed hc (List.mem_of_getElem? he)) hd

theorem fan_placed (D : Filling) (J : JoinedDisk D.1 D.2) (hJ : J.Exact)
    (u : Seeds) (w : Option (ℕ×ℕ)) (a : List ℕ) {c}
    (hc : fanFrom J u w a = some c) : Placed c.disk := by
  apply descend_placed a _ hc
  cases w <;> exact cap_placed hJ

end CriticalFK.P656
