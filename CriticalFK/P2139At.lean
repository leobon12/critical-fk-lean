import CriticalFK.P2139Panel

/-! P2139: the ball which a table gives to a side is the same in two related explorations. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2139
open I01 S03 S08 S48 P656 P659 P2046

theorem findIdx_rel {α β : Type*} {R : α → β → Prop} {p : α → Bool} {q : β → Bool} {a : List α} {b : List β} (h : List.Forall₂ R a b)
    (hpq : ∀ a b, R a b → p a = q b) : a.findIdx? p = b.findIdx? q := by
  induction h with
  | nil => rfl
  | cons h1 _ ih => simp only [List.findIdx?_cons, hpq _ _ h1, ih]

variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l} {S : Across x y} {tw : Bool}
  {c : FanCaller (ST1.representative x.1.1)} {d : FanCaller (ST1.representative y.1.1)}

theorem step_eq (h : P1589.Rel S tw c d) (hc : P1589.Good x c) (hd : P1589.Good y d) (w : ℚ × ℚ) : stepOf x c w = stepOf y d w := by
  refine findIdx_rel (h.trace hc hd) fun a b hab => ?_
  rw [h.per, show b.child.filling.1 = a.child.filling.1 from (congrArg Sigma.fst hab.2.1.choose).symm]

theorem cuts_eq (h : P1589.Rel S tw c d) (hc : P1589.Good x c) (hd : P1589.Good y d) (T : Table) (a : S12.Address) :
    cuts x T c a = cuts y T d a := by
  unfold cuts; simp only [step_eq h hc hd]

theorem get_rel (h : P1589.Rel S tw c d) (hc : P1589.Good x c) (hd : P1589.Good y d) (i : ℕ) :
    (∀ e, (callerTrace x c)[i]? = some e → ∃ e', (callerTrace y d)[i]? = some e' ∧ EventRel S tw e e') ∧
      ∀ e', (callerTrace y d)[i]? = some e' → ∃ e, (callerTrace x c)[i]? = some e ∧ EventRel S tw e e' := by
  have h1 := forall₂_get (h.trace hc hd) i
  refine ⟨fun e he => ?_, fun e' he => option_rel_right h1 he⟩
  rw [he] at h1
  cases h2 : (callerTrace y d)[i]? with
  | none => rw [h2] at h1; cases h1
  | some e' => rw [h2] at h1; cases h1 with | some h => exact ⟨e', rfl, h⟩

theorem state_rel (h : P1589.Rel S tw c d) (hc : P1589.Good x c) (hd : P1589.Good y d) (i : ℕ) :
    Option.Rel (StateRel S) (stateAt x c i) (stateAt y d i) := by
  unfold stateAt
  split_ifs with hi
  · rw [h.target hc.1 hd.1]
    cases ht : c.target x with
    | none => exact .none
    | some t =>
      have hp : 0 < c.disk.boundary.length := by
        rw [boundary_length]; have := target_perimeter hc.1 (by simp [ht]); omega
      refine .some ⟨h.disks, ?_⟩
      dsimp only
      rw [h.disks.boundary S.number, h.source, idxOf_map_perm, frameAt_map hp]
  · have h1 := forall₂_get (h.trace hc hd) (i-1)
    cases h2 : (callerTrace x c)[i-1]? <;> cases h3 : (callerTrace y d)[i-1]? <;> rw [h2, h3] at h1
    · exact .none
    · cases h1
    · cases h1
    · cases h1 with | some h1 => exact .some h1.2.2.1

theorem state_left (h : P1589.Rel S tw c d) (hc : P1589.Good x c) (hd : P1589.Good y d) {i : ℕ} {z} (hz : stateAt x c i = some z) :
    ∃ z', stateAt y d i = some z' ∧ StateRel S z z' := by
  have h1 := state_rel h hc hd i
  rw [hz] at h1
  cases h2 : stateAt y d i with
  | none => rw [h2] at h1; cases h1
  | some z' => rw [h2] at h1; cases h1 with | some h => exact ⟨z', rfl, h⟩

/-- A step starts from the state before it. -/
theorem event_at (hc : P1589.Good x c) {i : ℕ} {e z} (he : (callerTrace x c)[i]? = some e) (hz : stateAt x c i = some z) : IsPeelEvent x z e := by
  refine (P1999.caller_step hc.2 he ?_).1
  unfold stateAt at hz
  unfold P872.before P872.start
  split_ifs at hz ⊢ with hi
  · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hz
    rw [ht]; rfl
  · exact hz

theorem stays_iff (F : Fair S) (h : P1589.Rel S tw c d) (hc : P1589.Good x c) (hd : P1589.Good y d) (T : Table) (a : S12.Address) (i : ℕ)
    {s s'} (hs : S.rel s s') : Stays x T c a i s ↔ Stays y T d a i s' := by
  unfold Stays
  rw [cuts_eq h hc hd, F.sides h.disks hs]
  refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun _ => forall_congr' fun _ => ?_
  constructor
  · intro h1 e' he'
    obtain ⟨e, he, hr⟩ := (get_rel h hc hd j).2 e' he'
    exact (F.sides hr.2.2.1.1 hs).1 (h1 e he)
  · intro h1 e he
    obtain ⟨e', he', hr⟩ := (get_rel h hc hd j).1 e he
    exact (F.sides hr.2.2.1.1 hs).2 (h1 e' he')

theorem off_iff (F : Fair S) (h : P1589.Rel S tw c d) (hc : P1589.Good x c) (hd : P1589.Good y d) (i : ℕ) {s s'} (hs : S.rel s s') :
    (∀ z, stateAt x c i = some z → s ∉ z.disk.sides ∨ ∃ e, (callerTrace x c)[i]? = some e ∧ Glued x z e s) ↔
      ∀ z, stateAt y d i = some z → s' ∉ z.disk.sides ∨ ∃ e, (callerTrace y d)[i]? = some e ∧ Glued y z e s' := by
  constructor
  · intro h1 z' hz'
    obtain ⟨z, hz, hr⟩ := option_rel_right (state_rel h hc hd i) hz'
    rcases h1 z hz with h2 | ⟨e, he, h2⟩
    · exact .inl ((F.sides hr.1 hs).not.1 h2)
    · obtain ⟨e', he', hq⟩ := (get_rel h hc hd i).1 e he
      exact .inr ⟨e', he', (glued_iff F hr hq hs).1 h2⟩
  · intro h1 z hz
    obtain ⟨z', hz', hr⟩ := state_left h hc hd hz
    rcases h1 z' hz' with h2 | ⟨e', he', h2⟩
    · exact .inl ((F.sides hr.1 hs).not.2 h2)
    · obtain ⟨e, he, hq⟩ := (get_rel h hc hd i).2 e' he'
      exact .inr ⟨e, he, (glued_iff F hr hq hs).2 h2⟩

theorem good_detached (hc : P1589.Good x c) {i : ℕ} {e} (he : (callerTrace x c)[i]? = some e) : P1589.Good x (detachedCaller x c e) :=
  ⟨detached_valid (List.mem_of_getElem? he), detached_located hc.2 (List.mem_of_getElem? he)⟩

/-- **Related callers give the same balls to related sides.** -/
theorem at_iff (F : Fair S) (hM : Marked S tw) (T : Table) (n : ℕ) : ∀ {c : FanCaller (ST1.representative x.1.1)}
    {d : FanCaller (ST1.representative y.1.1)}, P1589.Rel S tw c d → P1589.Good x c → P1589.Good y d → ∀ (a : S12.Address) {s s'}, S.rel s s' → ∀ B,
      At x T n c a s B ↔ At y T n d a s' B := by
  induction n with
  | zero => exact fun _ _ _ _ _ _ _ _ => Iff.rfl
  | succ n ih =>
    intro c d h hc hd a s s' hs B
    unfold At
    rw [cuts_eq h hc hd]
    simp only [stays_iff F h hc hd T a _ hs, off_iff F h hc hd _ hs, step_eq h hc hd]
    refine exists_congr fun w => exists_congr fun Bs => and_congr_right fun _ => or_congr Iff.rfl (or_congr Iff.rfl ?_)
    refine exists_congr fun i => exists_congr fun w' => exists_congr fun Bs' => exists_congr fun j => ?_
    -- one step on both sides
    have key : ∀ {z z' e e'}, stateAt x c j = some z → stateAt y d j = some z' → (callerTrace x c)[j]? = some e →
        (callerTrace y d)[j]? = some e' → StateRel S z z' → EventRel S tw e e' → ∀ {r r'}, S.rel r r' →
        (((r = s ∧ s ∈ e.child.sides) ∨ Mate x z e s r) ∧ At x T n (detachedCaller x c e) (a ++ [i]) r B ↔
          ((r' = s' ∧ s' ∈ e'.child.sides) ∨ Mate y z' e' s' r') ∧ At y T n (detachedCaller y d e') (a ++ [i]) r' B) := by
      intro z z' e e' hz hz' he he' hzz hee r r' hr
      have h1 : r = s ↔ r' = s' := ⟨fun q => by subst q; exact F.uniq hr hs, fun q => by subst q; exact F.uniq' hr hs⟩
      have h2 : Mate x z e s r ↔ Mate y z' e' s' r' :=
        mateOf_iff F (panel_rel F hzz (event_at hc he hz) (event_at hd he' hz') hee) hee.2.1 hs hr
      rw [h1, F.sides hee.2.1 hs, h2, ih (P1589.detached_rel hM h hc hd (List.mem_of_getElem? he) (List.mem_of_getElem? he') hee)
        (good_detached hc he) (good_detached hd he') (a ++ [i]) hr B]
    constructor
    · rintro ⟨z, e, r, h1, h2, h3, h4, h5, h6⟩
      obtain ⟨z', hz', hzz⟩ := state_left h hc hd h3
      obtain ⟨e', he', hee⟩ := (get_rel h hc hd j).1 e h4
      have hm : r ∈ e.child.sides := by rcases h5 with ⟨rfl, h5⟩ | h5; exacts [h5, h5.1]
      obtain ⟨r', -, hr⟩ := rel_left hee.2.1 hm
      obtain ⟨h7, h8⟩ := (key h3 hz' h4 he' hzz hee hr).1 ⟨h5, h6⟩
      exact ⟨z', e', r', h1, h2, hz', he', h7, h8⟩
    · rintro ⟨z', e', r', h1, h2, h3, h4, h5, h6⟩
      obtain ⟨z, hz, hzz⟩ := option_rel_right (state_rel h hc hd j) h3
      obtain ⟨e, he, hee⟩ := (get_rel h hc hd j).2 e' h4
      have hm : r' ∈ e'.child.sides := by rcases h5 with ⟨rfl, h5⟩ | h5; exacts [h5, h5.1]
      obtain ⟨r, -, hr⟩ := rel_right hee.2.1 hm
      obtain ⟨h7, h8⟩ := (key hz h3 he h4 hzz hee hr).2 ⟨h5, h6⟩
      exact ⟨z, e, r, h1, h2, hz, he, h7, h8⟩

end CriticalFK.P2139
