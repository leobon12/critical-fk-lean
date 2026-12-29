import CriticalFK.P1999Below

/-! P1999: callers which are related by `P1589.Rel` along a relabelling are the same callers. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1999
open ST1 S03 S08 I01 P526 P656 P659 P1948 P1589

variable {k : ℕ} {x y : FiniteSample k}

/-- One step along a trace, with the property that every state is located. -/
theorem located_step (fuel : ℕ) : ∀ (z : PeelState (representative x.1.1)) (l : ℕ) (e z'),
    Located z.disk → (peelTrace x fuel z)[l]? = some e → P872.before z (peelTrace x fuel z) l = some z' →
    IsPeelEvent x z' e ∧ Located z'.disk := by
  induction fuel with
  | zero => intro z l e z' _ h; simp [peelTrace] at h
  | succ fuel ih =>
    intro z l e z' hz h hb
    unfold peelTrace at h hb
    cases hn : nextPeel x z with
    | none => simp [hn] at h
    | some a =>
      simp only [hn] at h hb
      have ha := P505.nextPeel_certificate hn
      cases l with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        simp only [P872.before, ite_true, Option.some.injEq] at hb
        subst h hb
        exact ⟨ha, hz⟩
      | succ l =>
        rw [List.getElem?_cons_succ] at h
        refine ih a.after l e z' (event_located hz ha).2 h ?_
        cases l with
        | zero => simpa [P872.before] using hb
        | succ l => simpa [P872.before] using hb

theorem caller_step {c : FanCaller (representative x.1.1)} (hc : Located c.disk) {l : ℕ} {e z}
    (h : (callerTrace x c)[l]? = some e) (hb : P872.before (P872.start x c) (callerTrace x c) l = some z) :
    IsPeelEvent x z e ∧ Located z.disk := by
  cases ht : c.target x with
  | none => simp [callerTrace, ht] at h
  | some t =>
    have e1 : callerTrace x c = peelTrace x (6 * (k+1) + 1) (P872.start x c) := by
      simp [callerTrace, ht, routeTrace, P872.start]
    rw [e1] at h hb
    exact located_step _ _ l e z hc h hb

variable {π : Equiv.Perm (Dart (ST4.size k))} {S : Across x y}
  (h : Carries π (representative x.1.1) (representative y.1.1))
  (hS : ∀ a b, S.rel a b → b = sideOf π (representative x.1.1) (representative y.1.1) a)

variable (S) in
/-- The same caller in both maps, with all its labels. -/
structure Twin (c : FanCaller (representative x.1.1)) (d : FanCaller (representative y.1.1)) : Prop where
  rel : Rel S false c d
  good : Good x c
  good' : Good y d
  faith : Faith c.disk
  faith' : Faith d.disk
  point : c.disk.filling.1 = 0 → d.disk.point = home h c.disk.point

variable {h} {c : FanCaller (representative x.1.1)} {d : FanCaller (representative y.1.1)}

include hS in
theorem Twin.placed (T : Twin S h c d) : Placed h c.disk d.disk := ⟨DiskRel.moved hS T.rel.disks, T.point⟩

theorem Twin.state (T : Twin S h c d) {l : ℕ} {e z z'} (he : (callerTrace x c)[l]? = some e)
    (hz : P872.before (P872.start x c) (callerTrace x c) l = some z)
    (hz' : P872.before (P872.start y d) (callerTrace y d) l = some z') : StateRel S z z' := by
  cases ht : c.target x with
  | none => simp [callerTrace, ht] at he
  | some t =>
    have ht' : d.target y = some (S.names t) := by rw [T.rel.target T.good.1 T.good'.1, ht]; rfl
    have hp : 0 < c.disk.boundary.length := by
      rw [boundary_length]; have := target_perimeter T.good.1 (by simp [ht]); omega
    unfold P872.before at hz hz'
    split_ifs at hz hz' with h0
    · cases hz; cases hz'
      refine ⟨T.rel.disks, ?_⟩
      unfold P872.start
      dsimp only
      rw [ht, ht', Option.getD_some, Option.getD_some, T.rel.disks.boundary S.number, T.rel.source, idxOf_map_perm, frameAt_map hp]
    · have h1 := forall₂_get (T.rel.trace T.good T.good') (l-1)
      cases h2 : (callerTrace x c)[l-1]? <;> cases h3 : (callerTrace y d)[l-1]? <;> rw [h2, h3] at h1 <;> rw [h2] at hz <;> rw [h3] at hz'
      · cases hz
      · cases hz
      · cases hz'
      · cases hz; cases hz'
        cases h1 with
        | some h1 => exact h1.2.2.1

/-- A list of related children has twins, if the point disks are moved. -/
theorem detached_twin (hM : Marked S false) (hS : ∀ a b, S.rel a b → b = sideOf π (representative x.1.1) (representative y.1.1) a)
    (T : Twin S h c d) : List.Forall₂ (Twin S h) (rawChildren x c) (rawChildren y d) := by
  have htr := T.rel.trace T.good T.good'
  have kid : ∀ {k : ℕ} {x : FiniteSample k} {c e : FanCaller (representative x.1.1)}, Faith c.disk → Good x c → e ∈ rawChildren x c →
      Good x e ∧ Faith e.disk := fun hf hg he =>
    ⟨hg.child (raw_perm.mem_iff.2 he), child_faith hf hg.2 (raw_perm.mem_iff.2 he)⟩
  have h1 : List.Forall₂ (fun a b => Rel S false a b ∧ (a.disk.filling.1 = 0 → b.disk.point = home h a.disk.point))
      (rawChildren x c) (rawChildren y d) := by
    refine forall₂_append ?_ ?_
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_iff_get]
      refine ⟨htr.length_eq, fun l h1 h2 => ?_⟩
      have e1 := List.getElem?_eq_getElem h1
      have e2 := List.getElem?_eq_getElem h2
      have hr : EventRel S false (callerTrace x c)[l] (callerTrace y d)[l] := (List.forall₂_iff_get.1 htr).2 l h1 h2
      refine ⟨detached_rel hM T.rel T.good T.good' (List.getElem_mem h1) (List.getElem_mem h2) hr, fun h0 => ?_⟩
      rw [P505.detachedCaller_disk] at h0 ⊢
      rw [P505.detachedCaller_disk]
      obtain ⟨z, hz⟩ := before_some e1
      obtain ⟨z', hz'⟩ := before_some e2
      obtain ⟨p1, -⟩ := caller_step T.good.2 e1 hz
      obtain ⟨p2, l2⟩ := caller_step T.good'.2 e2 hz'
      exact child_point h hS (T.state e1 hz hz') l2 p1 p2 hr h0
    · have h2 := terminal_rel T.rel T.good T.good'
      cases h3 : terminalCaller x c with
      | none =>
        cases h4 : terminalCaller y d with
        | none => exact .nil
        | some b => rw [h3, h4] at h2; cases h2
      | some a =>
        cases h4 : terminalCaller y d with
        | none => rw [h3, h4] at h2; cases h2
        | some b =>
          rw [h3, h4] at h2
          cases h2 with
          | some h2 => exact .cons ⟨h2, fun h0 => absurd (terminal_shape h3).1 (by omega)⟩ .nil
  refine (forall₂_members h1).imp fun a b hab => ?_
  obtain ⟨ha, hb, hr, hp⟩ := hab
  exact ⟨hr, (kid T.faith T.good ha).1, (kid T.faith' T.good' hb).1, (kid T.faith T.good ha).2, (kid T.faith' T.good' hb).2, hp⟩

/-- The order of the children only looks at the perimeters. -/
theorem sorted_twin {W : FanCaller (representative x.1.1) → FanCaller (representative y.1.1) → Prop}
    (hW : ∀ a b, W a b → b.disk.filling.1 = a.disk.filling.1)
    (hr : List.Forall₂ W (rawChildren x c) (rawChildren y d)) : List.Forall₂ W (callerChildren x c) (callerChildren y d) := by
  apply forall₂_sort hr
  intro a b a' b' hab hab'
  simp only [hW _ _ hab, hW _ _ hab']

theorem last_exists {k : ℕ} {x : FiniteSample k} (c : FanCaller (representative x.1.1)) :
    lastDisk x c = c.disk ∧ (callerTrace x c).getLast? = none ∨ ∃ e, (callerTrace x c).getLast? = some e ∧ lastDisk x c = e.after.disk ∧
      0 < e.after.disk.filling.1 := by
  unfold lastDisk
  cases hl : (callerTrace x c).getLast? with
  | none => exact .inl ⟨rfl, rfl⟩
  | some e =>
    refine .inr ⟨e, rfl, rfl, ?_⟩
    have hm := List.mem_of_getLast? hl
    unfold callerTrace at hm
    cases ht : c.target x with
    | none => rw [ht] at hm; simp at hm
    | some t =>
      rw [ht] at hm
      obtain ⟨z, hz⟩ : ∃ z, IsPeelEvent x z e := by
        have : ∀ (fuel : ℕ) (z : PeelState (representative x.1.1)), e ∈ peelTrace x fuel z → ∃ z, IsPeelEvent x z e := by
          intro fuel
          induction fuel with
          | zero => intro z h; simp [peelTrace] at h
          | succ fuel ih =>
            intro z h
            unfold peelTrace at h
            cases hn : nextPeel x z with
            | none => simp [hn] at h
            | some a =>
              simp only [hn, List.mem_cons] at h
              rcases h with rfl | h
              · exact ⟨z, nextPeel_some hn⟩
              · exact ih _ h
        exact this _ _ hm
      have := valid_perimeter hz.2.1
      dsimp [SlotFrame.lengths, SideLengths.perimeter] at this
      omega

theorem Twin.local_ (hM : Marked S false) (hS : ∀ a b, S.rel a b → b = sideOf π (representative x.1.1) (representative y.1.1) a)
    (T : Twin S h c d) : Local h (Twin S h) c d := by
  have htr := T.rel.trace T.good T.good'
  have hraw := detached_twin hM hS T
  refine ⟨flags_move h (T.placed hS).1, by have := T.rel.blue; simpa using this, (T.placed hS).cell,
    sorted_twin (fun _ _ t => t.rel.per) hraw, hraw, htr.length_eq, ?_, ?_, ⟨T.faith, T.good.2⟩, ⟨T.faith', T.good'.2⟩⟩
  · intro l e e' z z' he he' hz hz'
    have hr := forall₂_get htr l
    rw [he, he'] at hr
    cases hr with
    | some hr => exact exposed_move h hS (T.state he hz hz') (caller_step T.good.2 he hz).1 (caller_step T.good'.2 he' hz').1 hr
  · have h1 := forall₂_last htr
    rcases last_exists (x := x) c with ⟨h2, h3⟩ | ⟨e, h2, h3, h5⟩ <;> rcases last_exists (x := y) d with ⟨h2', h3'⟩ | ⟨e', h2', h3', h5'⟩
    · rw [h2, h2']; exact (T.placed hS).cell
    · rw [h3, h2'] at h1; cases h1
    · rw [h2, h3'] at h1; cases h1
    · rw [h2, h2'] at h1
      rw [h3, h3']
      cases h1 with
      | some h1 => exact cell_move h (DiskRel.moved hS h1.2.2.1.1) (fun h0 => by omega)

/-- **Twins are the same caller.** -/
theorem Twin.same (hM : Marked S false) (hS : ∀ a b, S.rel a b → b = sideOf π (representative x.1.1) (representative y.1.1) a)
    (T : Twin S h c d) : Same x y h c d :=
  bisim_same (fun _ _ t => t.placed hS) (fun _ _ t => t.local_ hM hS) T
end CriticalFK.P1999
