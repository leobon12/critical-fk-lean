import CriticalFK.P2000Event
import CriticalFK.P1153Child
import CriticalFK.P874Own
import CriticalFK.P1972Flags

/-! P2000: one caller. All states of its exploration are located and faithful; different steps detach different disks, also when these are points;
so the step which detaches a given child is known (`detach_unique`, `terminal_apart`). `exposed_eq`: what a step exposes, by darts. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2000
open I01 S03 S08 S48 P490 P656 P659

variable {k : ℕ} {x : FiniteSample k}

/-- A caller whose disk lies well in the map. -/
structure Fit (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) : Prop where
  valid : CallerValid c
  loc : Located c.disk
  faith : Faithful c.disk

variable {c : FanCaller (ST1.representative x.1.1)}

theorem before_some {l : ℕ} {e} (h : (callerTrace x c)[l]? = some e) : ∃ z, P872.before (P872.start x c) (callerTrace x c) l = some z := by
  unfold P872.before
  split_ifs with h0
  · exact ⟨_, rfl⟩
  · have := (List.getElem?_eq_some_iff.mp h).1
    rw [List.getElem?_eq_getElem (by omega)]; exact ⟨_, rfl⟩

theorem before_succ {l : ℕ} {e} (h : (callerTrace x c)[l]? = some e) :
    P872.before (P872.start x c) (callerTrace x c) (l+1) = some e.after := by
  simp [P872.before, h]

theorem exact_loc {D : EmbeddedDisk (ST1.representative x.1.1)} (h : Located D) : P872.Exact D :=
  ⟨h.flip, h.cross, fun a ha => h.next a fun hs => hs.uncrossed ha⟩

theorem state_fit (hc : Fit x c) : ∀ (l : ℕ) {z}, P872.before (P872.start x c) (callerTrace x c) l = some z →
    Located z.disk ∧ Faithful z.disk ∧ range z.disk.dart ⊆ range c.disk.dart := by
  intro l
  induction l with
  | zero => intro z hz; simp only [P872.before, ite_true, Option.some.injEq] at hz; subst hz; exact ⟨hc.loc, hc.faith, le_rfl⟩
  | succ l ih =>
    intro z hz
    cases he : (callerTrace x c)[l]? with
    | none => simp [P872.before, he] at hz
    | some e =>
      rw [before_succ he] at hz
      cases hz
      obtain ⟨w, hw⟩ := before_some he
      obtain ⟨h1, h2, h3⟩ := ih hw
      have h4 := (P872.callerTrace_step (exact_loc hc.loc) he hw).1
      exact ⟨(event_located h1 h4).2, (event_faithful h2 h4).2, (P874.event_split (P1972.good_of h1) h4).after.trans h3⟩

theorem step_fit (hc : Fit x c) {l : ℕ} {e z} (h : (callerTrace x c)[l]? = some e)
    (hz : P872.before (P872.start x c) (callerTrace x c) l = some z) : IsPeelEvent x z e ∧ Located z.disk ∧ Faithful z.disk :=
  ⟨(P872.callerTrace_step (exact_loc hc.loc) h hz).1, (state_fit hc l hz).1, (state_fit hc l hz).2.1⟩

theorem later_sub (hc : Fit x c) {l : ℕ} {e} (h : (callerTrace x c)[l]? = some e) : ∀ (m : ℕ) {z},
    P872.before (P872.start x c) (callerTrace x c) (l+1+m) = some z → range z.disk.dart ⊆ range e.after.disk.dart := by
  intro m
  induction m with
  | zero => intro z hz; rw [Nat.add_zero, before_succ h] at hz; cases hz; exact le_rfl
  | succ m ih =>
    intro z hz
    cases he : (callerTrace x c)[l+1+m]? with
    | none => simp [P872.before, ← Nat.add_assoc, he] at hz
    | some f =>
      rw [← Nat.add_assoc, before_succ he] at hz
      cases hz
      obtain ⟨w, hw⟩ := before_some he
      obtain ⟨h1, h2, -⟩ := step_fit hc he hw
      exact (P874.event_split (P1972.good_of h2) h1).after.trans (ih hw)

theorem trace_fit (hc : Fit x c) {e} (h : e ∈ callerTrace x c) :
    (Located e.child ∧ Faithful e.child) ∧ Located e.after.disk ∧ Faithful e.after.disk := by
  obtain ⟨l, hl⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨z, hz⟩ := before_some hl
  obtain ⟨h1, h2, h3⟩ := step_fit hc hl hz
  exact ⟨⟨(event_located h2 h1).1, (event_faithful h3 h1).1⟩, (event_located h2 h1).2, (event_faithful h3 h1).2⟩

theorem terminal_disk {e : FanCaller (ST1.representative x.1.1)} (he : terminalCaller x c = some e) :
    e.disk = (((callerTrace x c).getLast?).map (·.after.disk)).getD c.disk ∧ e.eligible ≠ [] := by
  unfold terminalCaller at he
  cases ht : c.target x with
  | none => simp [ht] at he
  | some t =>
    simp only [ht, bind, Option.bind] at he
    split_ifs at he with h
    cases he; exact ⟨rfl, h⟩

theorem fit_child (hc : Fit x c) {e} (he : e ∈ callerChildren x c) : Fit x e := by
  refine ⟨child_valid hc.valid he, child_located hc.loc he, ?_⟩
  simp only [callerChildren, List.mem_mergeSort, List.mem_append, List.mem_map, Option.mem_toList] at he
  rcases he with ⟨a, ha, rfl⟩ | he
  · rw [P505.detachedCaller_disk]; exact (trace_fit hc ha).1.2
  · rw [(terminal_disk he).1]
    cases hl : (callerTrace x c).getLast? with
    | none => exact hc.faith
    | some a => exact (trace_fit hc (last_event hl)).2.2

theorem fit_descend (a : List ℕ) : ∀ {c d : FanCaller (ST1.representative x.1.1)}, Fit x c → descendCaller x c a = some d → Fit x d := by
  induction a with
  | nil => intro c d hc h; cases Option.some.inj h; exact hc
  | cons i a ih =>
    intro c d hc h
    obtain ⟨c', h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact ih (fit_child hc (List.mem_of_getElem? h1)) h2

/-- **Different steps detach different disks**, also if these are points. -/
theorem detach_unique (hc : Fit x c) {l l' : ℕ} {e e'} (h : (callerTrace x c)[l]? = some e) (h' : (callerTrace x c)[l']? = some e')
    (he : detachedCaller x c e = detachedCaller x c e') : l = l' := by
  rcases Nat.eq_zero_or_pos e.child.filling.1 with h0 | h0
  swap
  · exact P1153.step_unique h h' h0 he
  have hd : e.child = e'.child := by rw [← P505.detachedCaller_disk x c e, he, P505.detachedCaller_disk]
  have key : ∀ {l l' : ℕ} {e e'}, (callerTrace x c)[l]? = some e → (callerTrace x c)[l']? = some e' → e.child = e'.child →
      e.child.filling.1 = 0 → l < l' → False := by
    intro l l' e e' h h' hd h0 hl
    obtain ⟨z, hz⟩ := before_some h
    obtain ⟨z', hz'⟩ := before_some h'
    obtain ⟨a1, a2, a3⟩ := step_fit hc h hz
    obtain ⟨b1, b2, b3⟩ := step_fit hc h' hz'
    obtain ⟨m, rfl⟩ : ∃ m, l' = l+1+m := ⟨l'-(l+1), by omega⟩
    obtain ⟨⟨d, hd'⟩, -⟩ := point_apart b3 b2 b1 (hd ▸ h0)
    obtain ⟨b, hb⟩ := later_sub hc h m hz' ⟨d, rfl⟩
    exact (point_apart a3 a2 a1 h0).2 b (by rw [hb, ← hd', hd])
  rcases lt_trichotomy l l' with h1 | h1 | h1
  · exact (key h h' hd h0 h1).elim
  · exact h1
  · exact (key h' h hd.symm (hd ▸ h0) h1).elim

/-- The caller which goes on at the end is no detached one. -/
theorem terminal_apart (hc : Fit x c) {l : ℕ} {e} (h : (callerTrace x c)[l]? = some e) : terminalCaller x c ≠ some (detachedCaller x c e) := by
  intro ht
  obtain ⟨h1, h2⟩ := terminal_disk ht
  have hv := terminal_valid hc.valid ht
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ h2
  have hp : 0 < (detachedCaller x c e).disk.filling.1 := by
    rw [← P656.boundary_length]; exact List.length_pos_of_mem (hv.2.1 u hu)
  rw [P505.detachedCaller_disk] at h1 hp
  obtain ⟨a, -⟩ := bd_exists e.child.filling.2 hp 0
  have hl := (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨m, hm⟩ : ∃ m, (callerTrace x c).length = l+1+m := ⟨(callerTrace x c).length-(l+1), by omega⟩
  obtain ⟨f, hf⟩ : ∃ f, (callerTrace x c)[l+m]? = some f := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hlast : (callerTrace x c).getLast? = some f := by
    rw [List.getLast?_eq_getElem?, show (callerTrace x c).length - 1 = l+m by omega, hf]
  rw [hlast] at h1
  have h1 : e.child = f.after.disk := h1
  have hb := before_succ hf
  rw [show l+m+1 = l+1+m by omega] at hb
  obtain ⟨z, hz⟩ := before_some h
  obtain ⟨a1, a2, -⟩ := step_fit hc h hz
  have h3 := (P874.event_split (P1972.good_of a2) a1).disj
  exact Set.disjoint_left.1 h3 ⟨a, rfl⟩ (later_sub hc h m hb (h1 ▸ ⟨a, rfl⟩))

/-- What a step exposes: the flags of the darts which it takes off, and the active side. -/
theorem exposed_eq {z : PeelState (ST1.representative x.1.1)} {a} (hz : Located z.disk) (ha : IsPeelEvent x z a) :
    exposedOperation x z a = (⋃ t ∈ {t | (.inl t : TutteSide _) ∈ range z.disk.dart \ (range a.child.dart ∪ range a.after.disk.dart)},
      range (ST1.flagInclusion (ST1.representative x.1.1).1.val t)) ∪ activeEdgeTrace z := by
  have hS := P874.event_split (P1972.good_of hz) ha
  have hact : activeEdgeTrace z ⊆ exposedOperation x z a := by
    unfold exposedOperation
    split
    · exact le_rfl
    · exact subset_union_right
  apply Subset.antisymm
  · intro q hq
    have hq0 := hq
    unfold exposedOperation at hq
    split at hq
    · exact .inr hq
    · rename_i s runs hs
      rcases hq with hq | hq
      · obtain ⟨t, ⟨i, h1, h2, u, h3, h4⟩, hq⟩ := mem_iUnion₂.1 hq
        refine .inl (mem_iUnion₂.2 ⟨t, hS.ring t ?_, hq⟩)
        unfold exposedOperation
        rw [hs]
        exact .inl (P874.slice_subset _ _ _ i h1 h2 h3 h4 ⟨_, rfl⟩)
      · exact .inr hq
  · refine union_subset (iUnion₂_subset fun t ht => ?_) hact
    obtain ⟨⟨d, hd⟩, hn⟩ := ht
    obtain ⟨-, -, h3⟩ := P874.event_cover (P1972.good_of hz) ha
    rcases h3 t ⟨d, hd⟩ with ⟨b, hb⟩ | ⟨b, hb⟩ | ⟨⟨s, runs, hs⟩, h⟩
    · exact (hn (.inl ⟨b, hb⟩)).elim
    · exact (hn (.inr ⟨b, hb⟩)).elim
    · unfold exposedOperation
      rw [hs]
      exact h.trans subset_union_left

end CriticalFK.P2000
