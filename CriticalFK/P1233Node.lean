import CriticalFK.P910Walk
import CriticalFK.P910Trace
import CriticalFK.P907Node

/-! P1233: the sorted children of one caller, read from its split and word; the level data of a sequence of callers. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P1233
open S48 P658 I01

section one
variable {k : ℕ} {x : FiniteSample k}

theorem steps_valid {c : FanCaller (ST1.representative x.1.1)} (ht : (c.target x).isSome) :
    (S08.runLengths (callerSplit x c) (callerSteps x c)).isSome := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ht
  have h := (P910.trace_perimeters (x := x) (6 * (k + 1) + 1)
    ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩).2
  unfold callerSplit callerSteps callerTrace
  rw [ht]
  exact Option.isSome_iff_exists.2 ⟨_, h⟩

/-- The children before sorting. -/
def raw (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) : List (FanCaller (ST1.representative x.1.1)) :=
  (callerTrace x c).map (detachedCaller x c) ++ (terminalCaller x c).toList

theorem children_sorted (c : FanCaller (ST1.representative x.1.1)) :
    callerChildren x c = (raw x c).mergeSort (P910.down fun d => d.disk.filling.1) := rfl

theorem raw_step (c : FanCaller (ST1.representative x.1.1)) {j : ℕ} (hj : j < (callerSteps x c).length) :
    ∃ ev, (callerTrace x c)[j]? = some ev ∧ (raw x c)[j]? = some (detachedCaller x c ev) := by
  rw [P910.steps_length] at hj
  refine ⟨_, List.getElem?_eq_getElem hj, ?_⟩
  rw [raw, List.getElem?_append_left (by simpa using hj), List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

theorem raw_key {c : FanCaller (ST1.representative x.1.1)} (hne : callerTrace x c ≠ []) {j : ℕ} {d : FanCaller (ST1.representative x.1.1)}
    (h : (raw x c)[j]? = some d) : (S08.childPerimeters (callerSplit x c) (callerSteps x c))[j]? = some d.disk.filling.1 := by
  have ht : (c.target x).isSome := by
    by_contra ht
    exact hne (P910.trace_nil (Option.not_isSome_iff_eq_none.1 ht))
  by_cases hj : j < (callerTrace x c).length
  · obtain ⟨r, hr⟩ := P910.caller_perimeters c ht
    obtain ⟨ev, h1, h2⟩ := raw_step c (j := j) (by rwa [P910.steps_length])
    obtain rfl := Option.some.inj (h.symm.trans h2)
    rw [hr, List.getElem?_append_left (by simpa using hj), List.getElem?_map, h1, P910.detached_disk]
    rfl
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (steps_valid ht)
    have hlt := (List.getElem?_eq_some_iff.1 h).1
    rw [raw, List.getElem?_append_right (by simpa using hj)] at h
    cases hd : terminalCaller x c with
    | none => simp [hd] at h
    | some e =>
      rw [hd] at h
      have h0 : j = (callerTrace x c).length := by
        simp only [raw, hd, List.length_append, List.length_map, Option.toList_some, List.length_singleton] at hlt
        omega
      subst h0
      have h1 : e = d := by simpa using h
      have h2 := P910.terminal_perimeter hd hne
      rw [hb] at h2
      rw [P488.children_eq hb, List.getElem?_append_right (by simp [P910.steps_length]), ← h1, ← h2]
      simp [P910.steps_length]

end one

/-- What is found at one index: cap, caller and its exploration in the disk which is rooted at the source. -/
structure Found (x : FanInput) (w : Window) (a : List ℕ) where
  E : FDisk
  ps : List (Piece E.1)
  cap : I01.JoinedDisk x.1.1 x.1.2
  chosen : I01.joinedDisk x.1.2 = some cap
  exact : cap.Exact
  caller : I01.FanCaller (ST1.representative cap.sample.1)
  reads : fanFrom cap x.2 w a = some caller
  busy : callerTrace (seeded cap x.2) caller ≠ []
  reroot : S03.DiskDart E.1.2 ≃ S03.DiskDart caller.disk.filling.2
  isReroot : IsReroot E.1 caller.disk.filling caller.sourceIndex reroot
  explores : Explores E (callerSplit (seeded cap x.2) caller) (callerSteps (seeded cap x.2) caller) ps
  trace : ∀ (i : ℕ) (ev : I01.PeelEvent (ST1.representative cap.sample.1)),
    (I01.callerTrace (seeded cap x.2) caller)[i]? = some ev →
    ∃ P : Piece E.1, ps[i]? = some P ∧ P.filling = ev.child.filling ∧
      ∃ σ : S03.DiskDart P.filling.2 ≃ S03.DiskDart ev.child.filling.2,
        ∀ b, ev.child.dart (σ b) = caller.disk.dart (reroot (P.dart b))

namespace Found
variable {x : FanInput} {w : Window} {a : List ℕ}

abbrev word (F : Found x w a) : P488.Word := (callerSplit (seeded F.cap x.2) F.caller, callerSteps (seeded F.cap x.2) F.caller)
abbrev size (F : Found x w a) : ℕ := F.caller.disk.filling.1

theorem target (F : Found x w a) : (F.caller.target (seeded F.cap x.2)).isSome := by
  by_contra ht
  exact F.busy (P910.trace_nil (Option.not_isSome_iff_eq_none.1 ht))

theorem unique (F : Found x w a) {J : I01.JoinedDisk x.1.1 x.1.2} (hJ : I01.joinedDisk x.1.2 = some J)
    {c : I01.FanCaller (ST1.representative J.sample.1)} (hc : fanFrom J x.2 w a = some c)
    (p : ∀ J : I01.JoinedDisk x.1.1 x.1.2, I01.FanCaller (ST1.representative J.sample.1) → Prop) (h : p J c) : p F.cap F.caller := by
  obtain rfl := Option.some.inj (F.chosen.symm.trans hJ)
  obtain rfl := Option.some.inj (F.reads.symm.trans hc)
  exact h

/-- The child at the place `i`, if the step `s` is sorted to this place. -/
theorem ranked (F : Found x w a) {i s : ℕ} (hs : s < F.word.2.length)
    (h : ∀ (α : Type) (key : α → ℕ) (l : List α) (c : α),
      (∀ (j : ℕ) (x : α), l[j]? = some x → (S08.childPerimeters F.word.1 F.word.2)[j]? = some (key x)) → (∀ j < F.word.2.length, ∃ x, l[j]? = some x) →
      l[s]? = some c → (l.mergeSort (P910.down key))[i]? = some c) :
    ∃ c, fanFrom F.cap x.2 w (a ++ [i]) = some c ∧ ∃ P : Piece F.E.1, F.ps[s]? = some P ∧ P.filling = c.disk.filling ∧
      ∃ σ : S03.DiskDart P.filling.2 ≃ S03.DiskDart c.disk.filling.2,
        ∀ b, c.disk.dart (σ b) = F.caller.disk.dart (F.reroot (P.dart b)) := by
  obtain ⟨ev, h1, h2⟩ := raw_step (x := seeded F.cap x.2) F.caller hs
  have h3 := h _ (fun d => d.disk.filling.1) (raw (seeded F.cap x.2) F.caller) _ (fun j x hx => raw_key F.busy hx)
    (fun j hj => (raw_step (x := seeded F.cap x.2) F.caller hj).imp' _ fun ev h => h.2) h2
  refine ⟨_, (P910.descend_snoc _ F.reads i).trans h3, ?_⟩
  rw [P910.detached_disk]
  exact F.trace s ev h1

end Found

end CriticalFK.P1233
#print axioms CriticalFK.P1233.Found.ranked
