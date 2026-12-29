import CriticalFK.P2000Link
import CriticalFK.P1374Cells
import CriticalFK.P1374Touch

/-! P2000: down the tree of callers. Related callers have the same children, detached at the same steps (`out_iff`), so windows and members
correspond, and φ carries the cell of every piece (`piece_match`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2000
open I01 S03 S08 S48 P490 P656 P659 P1948

theorem forall₂_index {α β : Type*} {R : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b) :
    List.Forall₂ (fun x y => R x y ∧ ∃ l : ℕ, a[l]? = some x ∧ b[l]? = some y) a b := by
  induction h with
  | nil => exact .nil
  | cons hab hs ih =>
    refine .cons ⟨hab, 0, rfl, rfl⟩ (ih.imp fun x y h => ?_)
    obtain ⟨h1, l, h2, h3⟩ := h
    exact ⟨h1, l+1, h2, h3⟩

variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l} {S : Across x y} {tw : Bool}
  {D : EmbeddedDisk (ST1.representative x.1.1)} {φ : ST1.FlagSphere (ST1.representative x.1.1).1.val → ST1.FlagSphere (ST1.representative y.1.1).1.val}

/-- Corresponding callers. -/
structure Pal (S : Across x y) (tw : Bool) (φ : ST1.FlagSphere (ST1.representative x.1.1).1.val → ST1.FlagSphere (ST1.representative y.1.1).1.val)
    (c : FanCaller (ST1.representative x.1.1)) (d : FanCaller (ST1.representative y.1.1)) : Prop where
  rel : CallerRel S tw c d
  fit : Fit x c
  fit' : Fit y d
  point : c.disk.filling.1 = 0 → φ c.disk.point = d.disk.point

variable {c : FanCaller (ST1.representative x.1.1)} {d : FanCaller (ST1.representative y.1.1)}

theorem Pal.trace (h : Pal S tw φ c d) : List.Forall₂ (EventRel S tw) (callerTrace x c) (callerTrace y d) :=
  h.rel.trace h.fit.valid h.fit'.valid h.fit.loc h.fit'.loc

theorem Pal.get (h : Pal S tw φ c d) (i : ℕ) : (∀ e, (callerTrace x c)[i]? = some e → ∃ e', (callerTrace y d)[i]? = some e' ∧ EventRel S tw e e') ∧
    ∀ e', (callerTrace y d)[i]? = some e' → ∃ e, (callerTrace x c)[i]? = some e ∧ EventRel S tw e e' := by
  have := forall₂_get h.trace i
  constructor
  · intro e he
    rw [he] at this
    cases h2 : (callerTrace y d)[i]? with
    | none => rw [h2] at this; cases this
    | some e' => rw [h2] at this; cases this with | some h => exact ⟨e', rfl, h⟩
  · exact fun e' he => option_rel_right this he

/-- The states before a step. -/
theorem Pal.before (h : Pal S tw φ c d) {i : ℕ} {e e'} (he : (callerTrace x c)[i]? = some e) (he' : (callerTrace y d)[i]? = some e') {z z'}
    (hz : P872.before (P872.start x c) (callerTrace x c) i = some z) (hz' : P872.before (P872.start y d) (callerTrace y d) i = some z') :
    StateRel S z z' := by
  cases i with
  | zero =>
    simp only [P872.before, ite_true, Option.some.injEq] at hz hz'
    subst hz hz'
    refine ⟨h.rel.disks, ?_⟩
    have ht : ∃ t, c.target x = some t := by
      cases ht : c.target x with
      | none => simp [callerTrace, ht] at he
      | some t => exact ⟨t, rfl⟩
    obtain ⟨t, ht⟩ := ht
    have ht' : d.target y = some (S.names t) := by rw [h.rel.target h.fit.valid h.fit'.valid, ht]; rfl
    have hp : 0 < c.disk.boundary.length := by
      rw [P656.boundary_length]; have := target_perimeter h.fit.valid (by simp [ht]); omega
    simp only [P872.start, ht, ht', Option.getD_some]
    rw [h.rel.disks.boundary S.number, h.rel.source, idxOf_map_perm, frameAt_map hp]
  | succ i =>
    obtain ⟨f, hf⟩ : ∃ f, (callerTrace x c)[i]? = some f :=
      ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp he).1; omega)⟩
    obtain ⟨f', hf', hr⟩ := (h.get i).1 f hf
    rw [before_succ hf] at hz
    rw [before_succ hf'] at hz'
    cases hz; cases hz'
    exact hr.2.2.1

/-- Related steps: cell of the child and exposed set. -/
theorem Pal.step (L : Link S.rel D φ) (h : Pal S tw φ c d) {i : ℕ} {e e'} (he : (callerTrace x c)[i]? = some e)
    (he' : (callerTrace y d)[i]? = some e') (hr : EventRel S tw e e') : (e.child.filling.1 = 0 → φ e.child.point = e'.child.point) ∧
    φ '' e.child.cell = e'.child.cell ∧ ∀ {z z'}, P872.before (P872.start x c) (callerTrace x c) i = some z →
      P872.before (P872.start y d) (callerTrace y d) i = some z' → φ '' exposedOperation x z e = exposedOperation y z' e' := by
  obtain ⟨z, hz⟩ := before_some he
  obtain ⟨z', hz'⟩ := before_some he'
  have hs := h.before he he' hz hz'
  obtain ⟨a1, a2, -⟩ := step_fit h.fit he hz
  obtain ⟨b1, b2, -⟩ := step_fit h.fit' he' hz'
  have hp := points_match L hs a2 b2 a1 b1 hr
  refine ⟨hp, L.cell hr.2.1 (event_located a2 a1).1 (event_located b2 b1).1 hp, fun {w w'} hw hw' => ?_⟩
  cases hz.symm.trans hw; cases hz'.symm.trans hw'
  exact exposed_match L hs a2 b2 a1 b1 hr

theorem Pal.last (L : Link S.rel D φ) (h : Pal S tw φ c d) : φ '' (lastDisk x c).cell = (lastDisk y d).cell := by
  have := forall₂_last h.trace
  unfold lastDisk
  cases hl : (callerTrace x c).getLast? with
  | none =>
    cases hl' : (callerTrace y d).getLast? with
    | none => exact L.cell h.rel.disks h.fit.loc h.fit'.loc h.point
    | some b => rw [hl, hl'] at this; cases this
  | some a =>
    cases hl' : (callerTrace y d).getLast? with
    | none => rw [hl, hl'] at this; cases this
    | some b =>
      rw [hl, hl'] at this
      cases this with
      | some he =>
        refine L.cell he.2.2.1.1 (trace_fit h.fit (last_event hl)).2.1 (trace_fit h.fit' (last_event hl')).2.1 fun h0 => ?_
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (last_event hl)
        obtain ⟨z, hz⟩ := before_some hi
        have := P874.valid_pos (step_fit h.fit hi hz).1.2.1
        exact absurd h0 this.ne'

/-- **The children correspond, with the steps which detach them.** -/
theorem Pal.children (hM : Marked S tw) (L : Link S.rel D φ) (h : Pal S tw φ c d) :
    List.Forall₂ (fun c' d' => Pal S tw φ c' d' ∧ ((∃ (i : ℕ) (e : _) (e' : _), (callerTrace x c)[i]? = some e ∧ (callerTrace y d)[i]? = some e' ∧
      c' = detachedCaller x c e ∧ d' = detachedCaller y d e') ∨ (terminalCaller x c = some c' ∧ terminalCaller y d = some d')))
      (callerChildren x c) (callerChildren y d) := by
  rcases Nat.eq_zero_or_pos c.disk.filling.1 with hp | hp
  · rw [children_zero h.fit.valid hp, children_zero h.fit'.valid (h.rel.per.trans hp)]; exact .nil
  let R : FanCaller (ST1.representative x.1.1) → FanCaller (ST1.representative y.1.1) → Prop := fun c' d' => CallerRel S tw c' d' ∧
    (c'.disk.filling.1 = 0 → φ c'.disk.point = d'.disk.point) ∧
      ((∃ (i : ℕ) (e : _) (e' : _), (callerTrace x c)[i]? = some e ∧ (callerTrace y d)[i]? = some e' ∧
      c' = detachedCaller x c e ∧ d' = detachedCaller y d e') ∨ (terminalCaller x c = some c' ∧ terminalCaller y d = some d'))
  have ht : List.Forall₂ R ((callerTrace x c).map (detachedCaller x c)) ((callerTrace y d).map (detachedCaller y d)) := by
    refine forall₂_map (forall₂_index h.trace) _ _ ?_
    rintro e e' ⟨hr, i, hi, hi'⟩
    refine ⟨detached_related hM h.rel hp hr, ?_, .inl ⟨i, e, e', hi, hi', rfl, rfl⟩⟩
    rw [P505.detachedCaller_disk, P505.detachedCaller_disk]
    exact (h.step L hi hi' hr).1
  have he : List.Forall₂ R (terminalCaller x c).toList (terminalCaller y d).toList := by
    refine option_rel_list (option_rel_enrich (terminal_related h.rel h.fit.valid h.fit'.valid h.fit.loc h.fit'.loc) ?_)
    intro a b ha hb hab
    refine ⟨hab, fun h0 => ?_, .inr ⟨ha, hb⟩⟩
    have hv := terminal_valid h.fit.valid ha
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ (terminal_disk ha).2
    have := List.length_pos_of_mem (hv.2.1 u hu)
    rw [P656.boundary_length] at this
    exact absurd h0 this.ne'
  have hs : List.Forall₂ R (callerChildren x c) (callerChildren y d) := by
    apply forall₂_sort (forall₂_append ht he)
    intro a b a' b' hab hab'
    simp only [hab.1.per, hab'.1.per]
  exact (forall₂_members hs).imp fun a b hab => ⟨⟨hab.2.2.1, fit_child h.fit hab.1, fit_child h.fit' hab.2.1, hab.2.2.2.1⟩, hab.2.2.2.2⟩

theorem Pal.child (hM : Marked S tw) (L : Link S.rel D φ) (h : Pal S tw φ c d) (i : ℕ) :
    ((callerChildren x c)[i]? = none ∧ (callerChildren y d)[i]? = none) ∨ ∃ c' d', (callerChildren x c)[i]? = some c' ∧ (callerChildren y d)[i]? = some d' ∧
      Pal S tw φ c' d' ∧ ((∃ (i : ℕ) (e : _) (e' : _), (callerTrace x c)[i]? = some e ∧ (callerTrace y d)[i]? = some e' ∧
      c' = detachedCaller x c e ∧ d' = detachedCaller y d e') ∨ (terminalCaller x c = some c' ∧ terminalCaller y d = some d')) := by
  have := forall₂_get (h.children hM L) i
  cases h1 : (callerChildren x c)[i]? with
  | none =>
    cases h2 : (callerChildren y d)[i]? with
    | none => exact .inl ⟨rfl, rfl⟩
    | some b => rw [h1, h2] at this; cases this
  | some a =>
    cases h2 : (callerChildren y d)[i]? with
    | none => rw [h1, h2] at this; cases this
    | some b => rw [h1, h2] at this; cases this with | some h => exact .inr ⟨a, b, rfl, rfl, h.1, h.2⟩

theorem out_iff (hM : Marked S tw) (L : Link S.rel D φ) (h : Pal S tw φ c d) (i j : ℕ) : Out x c i j ↔ Out y d i j := by
  rcases h.child hM L i with ⟨h1, h2⟩ | ⟨c', d', h1, h2, -, h3⟩
  · constructor
    · rintro ⟨e, -, he⟩; rw [h1] at he; cases he
    · rintro ⟨e, -, he⟩; rw [h2] at he; cases he
  constructor
  · rintro ⟨e, he, hc⟩
    obtain ⟨e', he', -⟩ := (h.get j).1 e he
    rw [h1] at hc; cases hc
    rcases h3 with ⟨m, f, f', b1, b2, b3, rfl⟩ | ⟨b1, -⟩
    · obtain rfl := detach_unique h.fit he b1 b3
      cases he'.symm.trans b2
      exact ⟨_, he', h2⟩
    · exact (terminal_apart h.fit he b1).elim
  · rintro ⟨e', he', hc⟩
    obtain ⟨e, he, -⟩ := (h.get j).2 e' he'
    rw [h2] at hc; cases hc
    rcases h3 with ⟨m, f, f', b1, b2, rfl, b3⟩ | ⟨-, b1⟩
    · obtain rfl := detach_unique h.fit' he' b2 b3
      cases he.symm.trans b1
      exact ⟨_, he, h1⟩
    · exact (terminal_apart h.fit' he' b1).elim

theorem past_iff (hM : Marked S tw) (L : Link S.rel D φ) (h : Pal S tw φ c d) (i : Option ℕ) (j : ℕ) : Past x c i j ↔ Past y d i j := by
  simp only [Past, out_iff hM L h]

theorem ahead_iff (hM : Marked S tw) (L : Link S.rel D φ) (h : Pal S tw φ c d) (i : Option ℕ) (j : ℕ) : Ahead x c i j ↔ Ahead y d i j := by
  simp only [Ahead, out_iff hM L h]

theorem window_match (hM : Marked S tw) (L : Link S.rel D φ) (h : Pal S tw φ c d) (i i' : Option ℕ) :
    φ '' windowCell x c i i' = windowCell y d i i' := by
  have hlen : (callerTrace y d).length = (callerTrace x c).length := h.trace.length_eq.symm
  ext q
  constructor
  · rintro ⟨p, ⟨j, e, h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩, rfl⟩
    · obtain ⟨e', he', hr⟩ := (h.get j).1 e h1
      obtain ⟨-, s1, s2⟩ := h.step L h1 he' hr
      refine .inl ⟨j, e', he', (past_iff hM L h _ _).1 h2, (ahead_iff hM L h _ _).1 h3, ?_⟩
      rcases h4 with h4 | ⟨z, hz, h4⟩
      · exact .inl (s1 ▸ mem_image_of_mem φ h4)
      · obtain ⟨z', hz'⟩ := before_some he'
        exact .inr ⟨z', hz', s2 hz hz' ▸ mem_image_of_mem φ h4⟩
    · exact .inr ⟨h1, by rw [hlen]; exact (past_iff hM L h _ _).1 h2, h.last L ▸ mem_image_of_mem φ h3⟩
  · rintro (⟨j, e', h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩)
    · obtain ⟨e, he, hr⟩ := (h.get j).2 e' h1
      obtain ⟨-, s1, s2⟩ := h.step L he h1 hr
      have hw {p} (hp : p ∈ e.child.cell ∨ ∃ z, P872.before (P872.start x c) (callerTrace x c) j = some z ∧ p ∈ exposedOperation x z e) :
        p ∈ windowCell x c i i' := .inl ⟨j, e, he, (past_iff hM L h _ _).2 h2, (ahead_iff hM L h _ _).2 h3, hp⟩
      rcases h4 with h4 | ⟨z', hz', h4⟩
      · rw [← s1] at h4; obtain ⟨p, hp, rfl⟩ := h4; exact ⟨p, hw (.inl hp), rfl⟩
      · obtain ⟨z, hz⟩ := before_some he
        rw [← s2 hz hz'] at h4; obtain ⟨p, hp, rfl⟩ := h4; exact ⟨p, hw (.inr ⟨z, hz, hp⟩), rfl⟩
    · rw [← h.last L] at h3
      obtain ⟨p, hp, rfl⟩ := h3
      exact ⟨p, .inr ⟨h1, by rw [← hlen]; exact (past_iff hM L h _ _).2 h2, hp⟩, rfl⟩

theorem descend_match (hM : Marked S tw) (L : Link S.rel D φ) (a : List ℕ) : ∀ {c d}, Pal S tw φ c d →
    (descendCaller x c a = none ∧ descendCaller y d a = none) ∨ ∃ c' d', descendCaller x c a = some c' ∧ descendCaller y d a = some d' ∧
      Pal S tw φ c' d' := by
  induction a with
  | nil => exact fun h => .inr ⟨_, _, rfl, rfl, h⟩
  | cons i a ih =>
    intro c d h
    simp only [descendCaller]
    rcases h.child hM L i with ⟨h1, h2⟩ | ⟨c', d', h1, h2, h3, -⟩
    · exact .inl ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩
    · rw [h1, h2]; exact ih h3

/-- **φ carries the cell of each piece.** -/
theorem piece_match (hM : Marked S tw) (L : Link S.rel D φ) (h : Pal S tw φ c d) (w : Piece) : φ '' pieceCell x c w = pieceCell y d w := by
  unfold pieceCell
  rcases descend_match hM L w.1 h with ⟨h1, h2⟩ | ⟨c', d', h1, h2, h3⟩
  · rw [h1, h2]; exact image_empty φ
  · rw [h1, h2]
    cases h4 : w.2 with
    | none => exact L.cell h3.rel.disks h3.fit.loc h3.fit'.loc h3.point
    | some i => exact window_match hM L h3 i.1 i.2

theorem member_match (hM : Marked S tw) (L : Link S.rel D φ) (h : Pal S tw φ c d) (w : Piece) (n : ℕ) : Member x c w n ↔ Member y d w n := by
  unfold Member
  cases h4 : w.2 with
  | none => rfl
  | some i =>
    dsimp only
    rcases descend_match hM L w.1 h with ⟨h1, h2⟩ | ⟨c', d', h1, h2, h3⟩
    · simp [h1, h2]
    · simp only [h1, h2, Option.some.injEq, exists_eq_left', out_iff hM L h3, past_iff hM L h3, ahead_iff hM L h3]

/-- A piece lies in the disk. -/
theorem piece_sub (hc : Fit x c) (w : Piece) : pieceCell x c w ⊆ c.disk.cell := by
  have base : ∀ {c' : FanCaller (ST1.representative x.1.1)}, Fit x c' → ∀ i i', windowCell x c' i i' ⊆ c'.disk.cell := by
    intro c' hc' i i'
    have hs : ∀ (j : ℕ) {z}, P872.before (P872.start x c') (callerTrace x c') j = some z → z.disk.cell ⊆ c'.disk.cell := by
      intro j
      induction j with
      | zero => intro z hz; simp only [P872.before, ite_true, Option.some.injEq] at hz; subst hz; exact le_rfl
      | succ j ih =>
        intro z hz
        cases he : (callerTrace x c')[j]? with
        | none => simp [P872.before, he] at hz
        | some e =>
          rw [before_succ he] at hz; cases hz
          obtain ⟨w, hw⟩ := before_some he
          obtain ⟨h1, h2, -⟩ := step_fit hc' he hw
          exact (P1374.event_cells (exact_loc h2) h1).2.trans (ih hw)
    rintro q (⟨j, e, h1, -, -, h4⟩ | ⟨-, -, h3⟩)
    · obtain ⟨z, hz⟩ := before_some h1
      obtain ⟨a1, a2, -⟩ := step_fit hc' h1 hz
      rcases h4 with h4 | ⟨w, hw, h4⟩
      · exact hs j hz ((P1374.event_cells (exact_loc a2) a1).1 h4)
      · cases hz.symm.trans hw
        exact hs j hz (P1374.exposed_sub (exact_loc a2) a1 h4)
    · unfold lastDisk at h3
      cases hl : (callerTrace x c').getLast? with
      | none => rw [hl] at h3; exact h3
      | some a =>
        rw [hl] at h3
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (last_event hl)
        exact hs _ (before_succ hi) h3
  unfold pieceCell
  cases h1 : descendCaller x c w.1 with
  | none => exact empty_subset _
  | some c' =>
    have hs := (P1374.descend_keep (Q := fun D => P872.Exact D ∧ D.cell ⊆ c.disk.cell) (fun z a hz ha =>
      ⟨⟨(P872.exact_event hz.1 ha).1, (P1374.event_cells hz.1 ha).1.trans hz.2⟩,
        ⟨(P872.exact_event hz.1 ha).2, (P1374.event_cells hz.1 ha).2.trans hz.2⟩⟩) w.1 ⟨exact_loc hc.loc, subset_rfl⟩ h1).2
    cases w.2 with
    | none => exact hs
    | some i => exact (base (fit_descend _ hc h1) _ _).trans hs

end CriticalFK.P2000
