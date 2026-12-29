import CriticalFK.P1158Tree
import CriticalFK.P659CallerTrace

/-! P1615: if D is cut off at or below a caller, then some step at the active edge of the caller (towards
one of its targets) leaves D in one piece, also if the route of the caller itself is empty. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1615
open I01 S03 S08 S48 P656 P659 P1158

variable {x : PalmSample} {D : ED x}

/-- Some step at the active edge of z leaves D in one piece. -/
def Opens (D : ED x) (z : PeelState (ST1.representative x.2.1.1.1)) : Prop :=
  ∃ z₁ a, IsPeelEvent x.2.1 z₁ a ∧ z₁.disk = z.disk ∧ z₁.frame.active = z.frame.active ∧
    (rg D ⊆ rg a.child ∨ rg D ⊆ rg a.after.disk)

/-- D is cut off by a step of the trace, or is left at its end and can be cut off later. -/
def Hits (D : ED x) (fuel : ℕ) (z : PeelState (ST1.representative x.2.1.1.1)) : Prop :=
  (∃ a ∈ peelTrace x.2.1 fuel z, rg D ⊆ rg a.child) ∨
    (rg D ⊆ rg (finalState x.2.1 fuel z).disk ∧ Opens D (finalState x.2.1 fuel z))

theorem core_rg {E : ED x} (h : core E = core D) : rg E = rg D := by
  rcases E with ⟨F, f, t, b⟩
  rcases D with ⟨G, g, u, c⟩
  unfold core at h
  have h1 := congrArg Prod.fst h
  dsimp only at h1
  cases h1
  rfl

theorem hits_none {fuel : ℕ} {z : PeelState (ST1.representative x.2.1.1.1)}
    (hn : nextPeel x.2.1 z = none) (h : Hits D fuel z) : Opens D z := by
  have h1 : peelTrace x.2.1 fuel z = [] := by cases fuel <;> simp [peelTrace, hn]
  have h2 : finalState x.2.1 fuel z = z := by simp [finalState, h1]
  rcases h with ⟨a, ha, -⟩ | ⟨-, h⟩
  · rw [h1] at ha; simp at ha
  · rwa [h2] at h

theorem hits_some {fuel : ℕ} {z : PeelState (ST1.representative x.2.1.1.1)} {b}
    (hn : nextPeel x.2.1 z = some b) (h : Hits D (fuel+1) z) :
    rg D ⊆ rg b.child ∨ (rg D ⊆ rg b.after.disk ∧ Hits D fuel b.after) := by
  obtain ⟨-, h2, h3⟩ := P913.trace_split (x := x.2.1) fuel b.after
  rcases h with ⟨a, ha, h⟩ | ⟨h, h'⟩
  · simp only [peelTrace, hn, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact .inl h
    · exact .inr ⟨h.trans (h2 a ha).1, .inl ⟨a, ha, h⟩⟩
  · rw [finalState_succ x.2.1 fuel z hn] at h h'
    exact .inr ⟨h.trans h3, .inr ⟨h, h'⟩⟩

theorem hits_opens {fuel : ℕ} {z : PeelState (ST1.representative x.2.1.1.1)}
    (h : Hits D (fuel+1) z) : Opens D z := by
  cases hn : nextPeel x.2.1 z with
  | none => exact hits_none hn h
  | some b => exact ⟨z, b, nextPeel_some hn, rfl, rfl, (hits_some hn h).imp_right And.left⟩

/-- The first state of a caller. -/
def start (c : FC x) (t : ℕ) : PeelState (ST1.representative x.2.1.1.1) :=
  ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩

theorem start_active {c : FC x} (hc : CallerValid (x := x.2.1) c) {t : ℕ} (ht : c.target x.2.1 = some t) :
    (start c t).frame.active = c.active := by
  have hp := target_perimeter hc (by simp [ht])
  exact frameAt_active _ (by rw [boundary_length]; exact hc.2.2.resolve_right (by omega))

theorem trace_start {c : FC x} {t : ℕ} (ht : c.target x.2.1 = some t) :
    callerTrace x.2.1 c = peelTrace x.2.1 (6 * (x.1 + 1) + 1) (start c t) := by
  simp [callerTrace, ht, routeTrace, start]

theorem terminal_state {c d : FC x} (hc : CallerValid (x := x.2.1) c) {t : ℕ} (ht : c.target x.2.1 = some t)
    (hd : terminalCaller x.2.1 c = some d) :
    d.disk = (finalState x.2.1 (6 * (x.1 + 1) + 1) (start c t)).disk ∧
      d.active = (finalState x.2.1 (6 * (x.1 + 1) + 1) (start c t)).frame.active := by
  have act : ∀ {l : List ℕ} {v : ℕ}, v ∈ l → l[l.idxOf v]?.getD 0 = v := by
    intro l v hv; rw [List.getElem?_idxOf hv]; rfl
  have hp := target_perimeter hc (by simp [ht])
  unfold finalState
  rw [← trace_start ht]
  unfold terminalCaller at hd
  simp only [ht, bind, Option.bind] at hd
  cases hl : (callerTrace x.2.1 c).getLast? with
  | none =>
    simp only [hl, Option.map_none, Option.getD_none] at hd ⊢
    split_ifs at hd
    cases hd
    refine ⟨rfl, ?_⟩
    rw [start_active hc ht]
    exact act (hc.active (by omega))
  | some a =>
    simp only [hl, Option.map_some, Option.getD_some] at hd ⊢
    split_ifs at hd
    cases hd
    refine ⟨rfl, act ?_⟩
    have ha := last_event hl
    rw [trace_start ht] at ha
    obtain ⟨z, hz⟩ := trace_event _ _ ha
    exact valid_active hz.2.1

/-- The route of a caller with D cut off at or below it. -/
theorem cut_hits : ∀ (a : List ℕ) (c g : FC x), CallerValid (x := x.2.1) c →
    descendCaller x.2.1 c a = some g → (∃ e ∈ callerTrace x.2.1 g, core e.child = core D) →
    ∃ t, c.target x.2.1 = some t ∧ Hits D (6 * (x.1 + 1) + 1) (start c t) := by
  intro a
  induction a with
  | nil =>
    intro c g hc hg he
    cases hg
    obtain ⟨e, he, hd⟩ := he
    cases ht : c.target x.2.1 with
    | none => simp [callerTrace, ht] at he
    | some t =>
      refine ⟨t, rfl, .inl ⟨e, ?_, (core_rg hd).ge⟩⟩
      rwa [← trace_start ht]
  | cons i a ih =>
    intro c g hc hg he
    simp only [descendCaller, Option.bind_eq_some_iff] at hg
    obtain ⟨d, hd, hg⟩ := hg
    have hm := List.mem_of_getElem? hd
    have hdg : rg D ⊆ rg d.disk := by
      obtain ⟨e, he, hh⟩ := he
      rw [← core_rg hh]
      have h1 := (P913.children_split (x := x.2.1) g).2 (detachedCaller x.2.1 g e) (by
        simp only [callerChildren, List.mem_mergeSort, List.mem_append, List.mem_map]
        exact .inl ⟨e, he, rfl⟩)
      rw [P505.detachedCaller_disk] at h1
      exact h1.trans (P913.descend_subset (x := x.2.1) a hg)
    cases ht : c.target x.2.1 with
    | none =>
      have h1 : callerTrace x.2.1 c = [] := by simp [callerTrace, ht]
      have h2 : terminalCaller x.2.1 c = none := by simp [terminalCaller, ht]
      simp [callerChildren, h1, h2] at hm
    | some t =>
      refine ⟨t, rfl, ?_⟩
      have hv := child_valid (x := x.2.1) hc hm
      simp only [callerChildren, List.mem_mergeSort, List.mem_append, List.mem_map, Option.mem_toList] at hm
      rcases hm with ⟨e, he, rfl⟩ | hm
      · rw [P505.detachedCaller_disk] at hdg
        rw [trace_start ht] at he
        exact .inl ⟨e, he, hdg⟩
      · obtain ⟨h1, h2⟩ := terminal_state hc ht hm
        obtain ⟨u, hu, h3⟩ := ih d g hv hg he
        obtain ⟨z, b, hb, h4, h5, h6⟩ := hits_opens h3
        refine .inr ⟨h1 ▸ hdg, z, b, hb, h4.trans h1, ?_, h6⟩
        rw [h5, start_active hv hu, h2]

end CriticalFK.P1615
