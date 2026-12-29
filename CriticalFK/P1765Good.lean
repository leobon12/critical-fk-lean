import CriticalFK.P1734Defs
import CriticalFK.P913Disjoint
import CriticalFK.P656Callers
import CriticalFK.P505Incidence

/-! P1765: if a route at or below a caller stops in D, then along the route of the caller every step has D in its child or in its survivor, and
the last state either is D with the active slot j, or the bridge or ring at its active slot misses D (a later route removes it). -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1765
open S03 I01 S08 S48 P490 P656 P1158 P1734

variable {x : PalmSample}

/-- The bridge or ring at the active slot misses D, seen by a step with the same active slot and perhaps another target. -/
def Miss (D : ED x) (z : PeelState (ST1.representative x.2.1.1.1)) : Prop :=
  Disjoint (rg z.disk) (rg D) ∨ ∃ b a, b.active = z.frame.active ∧ IsPeelEvent x.2.1 ⟨z.disk, b⟩ a ∧
    (rg D ⊆ rg a.child ∨ rg D ⊆ rg a.after.disk)

def Stop (D : ED x) (j : ℕ) (z : PeelState (ST1.representative x.2.1.1.1)) : Prop :=
  core z.disk = core D ∧ z.disk.boundary.idxOf z.frame.active = j

def Good (D : ED x) (j : ℕ) : List (PeelEvent (ST1.representative x.2.1.1.1)) → PeelState (ST1.representative x.2.1.1.1) → Prop
  | [], z => Miss D z ∨ Stop D j z
  | a :: l, z => (Disjoint (rg z.disk) (rg D) ∨ rg D ⊆ rg a.child ∨ rg D ⊆ rg a.after.disk) ∧ Good D j l a.after

variable {D : ED x} {j : ℕ}

theorem trace_none {fuel : ℕ} {z : PeelState (ST1.representative x.2.1.1.1)} (hn : nextPeel x.2.1 z = none) : peelTrace x.2.1 fuel z = [] := by
  cases fuel <;> simp [peelTrace, hn]

theorem trace_some {fuel : ℕ} {z : PeelState (ST1.representative x.2.1.1.1)} {a} (hn : nextPeel x.2.1 z = some a) :
    peelTrace x.2.1 (fuel + 1) z = a :: peelTrace x.2.1 fuel a.after := by simp [peelTrace, hn]

theorem good_disjoint (fuel : ℕ) (z : PeelState (ST1.representative x.2.1.1.1)) (h : Disjoint (rg z.disk) (rg D)) :
    Good D j (peelTrace x.2.1 fuel z) z := by
  induction fuel generalizing z with
  | zero => exact .inl (.inl h)
  | succ fuel ih =>
    cases hn : nextPeel x.2.1 z with
    | none => rw [trace_none hn]; exact .inl (.inl h)
    | some a =>
      rw [trace_some hn]
      exact ⟨.inl h, ih _ (h.mono_left (P913.event_split (nextPeel_some hn)).2.1)⟩

/-- D is cut off by a step of the route. -/
theorem good_child (fuel : ℕ) (z : PeelState (ST1.representative x.2.1.1.1)) {e} (he : e ∈ peelTrace x.2.1 fuel z) (h : rg D ⊆ rg e.child) :
    Good D j (peelTrace x.2.1 fuel z) z := by
  induction fuel generalizing z with
  | zero => simp [peelTrace] at he
  | succ fuel ih =>
    cases hn : nextPeel x.2.1 z with
    | none => rw [trace_none hn] at he; cases he
    | some a =>
      rw [trace_some hn] at he ⊢
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨.inr (.inl h), good_disjoint _ _ ((P913.event_split (nextPeel_some hn)).2.2.symm.mono_right h)⟩
      · exact ⟨.inr (.inr (h.trans ((P913.trace_split fuel a.after).2.1 e he).1)), ih _ he⟩

/-- D lies in the last survivor. -/
theorem good_last (fuel : ℕ) (z : PeelState (ST1.representative x.2.1.1.1)) (h : rg D ⊆ rg (finalState x.2.1 fuel z).disk)
    (h' : Miss D (finalState x.2.1 fuel z) ∨ Stop D j (finalState x.2.1 fuel z)) : Good D j (peelTrace x.2.1 fuel z) z := by
  induction fuel generalizing z with
  | zero => exact h'
  | succ fuel ih =>
    cases hn : nextPeel x.2.1 z with
    | none =>
      have h0 : finalState x.2.1 (fuel + 1) z = z := by simp [finalState, trace_none hn]
      rw [trace_none hn]; rw [h0] at h'; exact h'
    | some a =>
      rw [finalState_succ _ _ _ hn] at h h'
      rw [trace_some hn]
      exact ⟨.inr (.inr (h.trans (P913.trace_split fuel a.after).2.2)), ih _ h h'⟩

abbrev fuelOf (x : PalmSample) : ℕ := 6 * (x.1 + 1) + 1
/-- The first and the last state of the route of a caller with target `t`. -/
def first (c : FC x) (t : ℕ) : PeelState (ST1.representative x.2.1.1.1) :=
  ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩

theorem trace_eq {c : FC x} {t : ℕ} (ht : c.target x.2.1 = some t) : callerTrace x.2.1 c = peelTrace x.2.1 (fuelOf x) (first c t) := by
  simp only [callerTrace, ht, routeTrace]; rfl

theorem source_lt {c : FC x} (hv : CallerValid (x := x.2.1) c) {t : ℕ} (ht : c.target x.2.1 = some t) : c.sourceIndex < c.disk.boundary.length := by
  rw [boundary_length]
  have := target_perimeter hv (by simp [ht])
  exact hv.2.2.resolve_right (by omega)

theorem first_active {c : FC x} (hv : CallerValid (x := x.2.1) c) {t : ℕ} (ht : c.target x.2.1 = some t) : (first c t).frame.active = c.active :=
  frameAt_active _ (source_lt hv ht)

/-- `lastDisk`, `lastSlot` and the terminal caller read the last state. -/
theorem last_state {c : FC x} (hv : CallerValid (x := x.2.1) c) {t : ℕ} (ht : c.target x.2.1 = some t) :
    lastDisk c = (finalState x.2.1 (fuelOf x) (first c t)).disk ∧
    lastSlot c = (finalState x.2.1 (fuelOf x) (first c t)).disk.boundary.idxOf (finalState x.2.1 (fuelOf x) (first c t)).frame.active ∧
    (finalState x.2.1 (fuelOf x) (first c t)).frame.active ∈ (finalState x.2.1 (fuelOf x) (first c t)).disk.boundary ∧
    ∀ d, terminalCaller x.2.1 c = some d → d.disk = lastDisk c ∧ d.sourceIndex = lastSlot c := by
  have key : lastDisk c = (finalState x.2.1 (fuelOf x) (first c t)).disk ∧
      ((callerTrace x.2.1 c).getLast?.map (·.after.frame.active)).getD c.active = (finalState x.2.1 (fuelOf x) (first c t)).frame.active := by
    unfold lastDisk finalState
    rw [← trace_eq ht]
    cases (callerTrace x.2.1 c).getLast? with
    | none => exact ⟨rfl, (first_active hv ht).symm⟩
    | some a => exact ⟨rfl, rfl⟩
  refine ⟨key.1, by unfold lastSlot; rw [key.2, key.1], ?_, fun d hd => ?_⟩
  · have h0 : (first c t).Valid := caller_initial hv ht
    unfold finalState
    cases hl : (peelTrace x.2.1 (fuelOf x) (first c t)).getLast? with
    | none => exact valid_active (x := x.2.1) h0
    | some a =>
      obtain ⟨y, hy⟩ := trace_event _ _ (last_event hl)
      exact valid_active (x := x.2.1) hy.2.1
  · unfold terminalCaller at hd
    simp only [ht, bind, Option.bind] at hd
    split_ifs at hd
    cases hd
    exact ⟨rfl, rfl⟩

theorem core_rg {E F : ED x} (h : core E = core F) : rg E = rg F := by
  obtain ⟨E, e, t, b⟩ := E
  obtain ⟨F, f, u, c⟩ := F
  have h1 := congrArg Prod.fst h
  cases h1; rfl

theorem target_of_child {c d : FC x} {i : ℕ} (h : (callerChildren x.2.1 c)[i]? = some d) : ∃ t, c.target x.2.1 = some t := by
  cases ht : c.target x.2.1 with
  | some t => exact ⟨t, rfl⟩
  | none => simp [callerChildren, callerTrace, terminalCaller, ht] at h

/-- **From a route to the routes of all callers above it.** -/
theorem up_good {g : FC x} (hg : (g.target x.2.1).isSome) (hD : rg D ⊆ rg g.disk)
    (hb : ∀ t, g.target x.2.1 = some t → Good D j (callerTrace x.2.1 g) (first g t)) (a : S12.Address) :
    ∀ (c : FC x), CallerValid (x := x.2.1) c → descendCaller x.2.1 c a = some g → ∀ t, c.target x.2.1 = some t →
      Good D j (callerTrace x.2.1 c) (first c t) := by
  induction a with
  | nil =>
    intro c hv hc t ht
    cases hc
    exact hb t ht
  | cons i a ih =>
    intro c hv hc t ht
    simp only [descendCaller, Option.bind_eq_some_iff] at hc
    obtain ⟨d, hd, hc⟩ := hc
    have hdm := List.mem_of_getElem? hd
    have hdv : CallerValid (x := x.2.1) d := child_valid hv hdm
    have hsub : rg D ⊆ rg d.disk := hD.trans (P913.descend_subset (x := x.2.1) a hc)
    simp only [callerChildren, List.mem_mergeSort, List.mem_append, List.mem_map, Option.mem_toList] at hdm
    rcases hdm with ⟨e, he, rfl⟩ | hdm
    · rw [P505.detachedCaller_disk] at hsub
      rw [trace_eq ht] at he ⊢
      exact good_child _ _ he hsub
    · obtain ⟨k1, k2, k3, k4⟩ := last_state hv ht
      obtain ⟨k5, k6⟩ := k4 d hdm
      set zf := finalState x.2.1 (fuelOf x) (first c t)
      obtain ⟨u, hu⟩ : ∃ u, d.target x.2.1 = some u := by
        cases a with
        | nil => cases hc; exact Option.isSome_iff_exists.1 hg
        | cons i' a =>
          simp only [descendCaller, Option.bind_eq_some_iff] at hc
          obtain ⟨d', hd', -⟩ := hc
          exact target_of_child hd'
      have hG := ih d hdv hc u hu
      have ed : (first d u).disk = zf.disk := k5.trans k1
      have ea : (first d u).frame.active = zf.frame.active := by
        rw [first_active hdv hu]
        unfold FanCaller.active
        rw [k6, k5, k2, k1, List.getElem?_idxOf k3]; rfl
      rw [trace_eq ht]
      refine good_last _ _ (by rw [← ed]; exact hsub) ?_
      rw [trace_eq hu] at hG
      cases hn : nextPeel x.2.1 (first d u) with
      | none =>
        rw [trace_none hn] at hG
        unfold Good Miss Stop at hG
        rw [ed, ea] at hG
        exact hG
      | some e =>
        rw [trace_some hn] at hG
        have he := nextPeel_some hn
        rcases hG.1 with h3 | h3
        · exact .inl (.inl (ed ▸ h3))
        · refine .inl (.inr ⟨(first d u).frame, e, ea, ?_, h3⟩)
          rw [← ed]; exact he

/-- Along the route of a caller at or above a route which stops in D. -/
theorem stop_good {g : FC x} (hg : (g.target x.2.1).isSome) (h1 : core (lastDisk g) = core D) (h2 : lastSlot g = j) (a : S12.Address)
    (c : FC x) (hv : CallerValid (x := x.2.1) c) (hc : descendCaller x.2.1 c a = some g) (t : ℕ) (ht : c.target x.2.1 = some t) :
    Good D j (callerTrace x.2.1 c) (first c t) := by
  have hgv : CallerValid (x := x.2.1) g := descend_valid a hv hc
  refine up_good hg ?_ (fun u hu => ?_) a c hv hc t ht
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hg
    rw [← core_rg h1, (last_state hgv hu).1]
    exact (P913.trace_split _ _).2.2
  · obtain ⟨k1, k2, -, -⟩ := last_state hgv hu
    rw [trace_eq hu]
    refine good_last _ _ ?_ (.inr ⟨by rw [← k1]; exact h1, by rw [← k2]; exact h2⟩)
    rw [← k1, core_rg h1]

/-- Along the route of a caller at or above a route which cuts off D. -/
theorem cut_good {c : FC x} (hv : CallerValid (x := x.2.1) c) (h : CutBelow D c) (t : ℕ) (ht : c.target x.2.1 = some t) :
    Good D j (callerTrace x.2.1 c) (first c t) := by
  obtain ⟨a, g, hc, e, he, h1⟩ := h
  obtain ⟨u, hu⟩ : ∃ u, g.target x.2.1 = some u := by
    cases hu : g.target x.2.1 with
    | some u => exact ⟨u, rfl⟩
    | none => simp [callerTrace, hu] at he
  refine up_good (by simp [hu]) ?_ (fun v hv' => ?_) a c hv hc t ht
  · rw [trace_eq hu] at he
    rw [← core_rg h1]
    exact ((P913.trace_split _ _).2.1 e he).1
  · rw [trace_eq hv'] at he ⊢
    exact good_child _ _ he (core_rg h1).ge

end CriticalFK.P1765
