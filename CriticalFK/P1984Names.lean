import CriticalFK.P1804Place
import CriticalFK.P1986Marks
import CriticalFK.P1921Index
import CriticalFK.P1646

/-! P1984: every slot which a chart sees has one birth: the rim of a root, or the inner or outer side of a ring (`nm`). A name belongs to one slot
only (`nm_unique`), so two maps with the same names correspond by a permutation of labels (`names_perm`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1984
open I01 S08 S03 P799 P873 P872 P865 P1514
open P1302 (callers childStep)

variable {c : FiniteChartCode} {x y : PalmSample} {a a' b : S12.Address}

theorem child_ne {u : S12.Address} (s : ℕ) : child u s ≠ [] ∧ child u s ≠ [0] := by
  unfold child
  split_ifs with h
  · simp
  · refine ⟨by simp, fun h1 => h ?_⟩
    have := congrArg List.length h1
    simpa using this

/-- The callers form a tree in the map x: they exist and different children leave their parent at different steps. -/
structure Half (c : FiniteChartCode) (x : PalmSample) : Prop where
  caller : ∀ a ∈ callers c, ∃ d, mosaicCaller x a = some d
  up : ∀ b ∈ callers c, b ≠ [] → b ≠ [0] → b.dropLast ∈ callers c
  kid : ∀ b ∈ callers c, b ≠ [] → b ≠ [0] → ∃ l, childStep x b = some l
  inj : ∀ b ∈ callers c, ∀ b' ∈ callers c, b ≠ [] → b ≠ [0] → b' ≠ [] → b' ≠ [0] → b.dropLast = b'.dropLast → childStep x b = childStep x b' → b = b'

theorem Half.up_under (H : Half c x) {n a : S12.Address} (h : Under n a) (ha : a ∈ callers c) : n ∈ callers c := by
  induction h with
  | refl => exact ha
  | @tail u v _ hv ih =>
    obtain ⟨s, rfl⟩ := hv
    refine ih ?_
    have := H.up _ ha (child_ne s).1 (child_ne s).2
    rwa [P1597.child_dropLast] at this
theorem Half.step (H : Half c x) {n : S12.Address} {s : ℕ} (h : child n s ∈ callers c) : childStep x (child n s) = some (birthStep x n s) := by
  obtain ⟨l, hl⟩ := H.kid _ h (child_ne s).1 (child_ne s).2
  rw [hl, P1986.birth_child hl]

theorem Half.apart (H : Half c x) {b : S12.Address} {s s' : ℕ} (hs : s ≠ s') (h : child b s ∈ callers c) (h' : child b s' ∈ callers c) :
    Disjoint (nameDarts x (child b s)) (nameDarts x (child b s')) := by
  obtain ⟨d, hd⟩ := H.caller _ h
  obtain ⟨d', hd'⟩ := H.caller _ h'
  obtain ⟨e, k, hk, he, -, h1, h2, -⟩ := birth_data hd
  obtain ⟨e', k', hk', he', -, h1', h2', -⟩ := birth_data hd'
  rw [h1, h1']
  refine (at_disj hk fun h3 => hs (child_inj (H.inj _ h _ h' (child_ne s).1 (child_ne s).2 (child_ne s').1 (child_ne s').2 ?_ ?_))).mono h2 h2'
  · rw [P1597.child_dropLast, P1597.child_dropLast]
  · rw [H.step h, H.step h', h3]

/-- Two callers: one lies strictly below the other, or they have no dart in common, or they are equal. -/
theorem Half.nest (H : Half c x) {n n' : S12.Address} (h : n ∈ callers c) (h' : n' ∈ callers c) :
    n = n' ∨ (∃ s, Under (child n s) n') ∨ (∃ s, Under (child n' s) n) ∨ Disjoint (nameDarts x n) (nameDarts x n') := by
  obtain ⟨d, hd⟩ := H.caller _ h
  obtain ⟨d', hd'⟩ := H.caller _ h'
  have key : ∀ ρ, Under ρ n → Under ρ n' →
      n = n' ∨ (∃ s, Under (child n s) n') ∨ (∃ s, Under (child n' s) n) ∨ Disjoint (nameDarts x n) (nameDarts x n') := by
    intro ρ h1 h2
    rcases under_cases h1 h2 with h3 | h3 | ⟨b, s, s', hs, h3, h4⟩
    · rcases under_strict h3 with h3 | h3
      · exact .inl h3
      · exact .inr (.inl h3)
    · rcases under_strict h3 with h3 | h3
      · exact .inl h3.symm
      · exact .inr (.inr (.inl h3))
    · obtain ⟨_, -, k⟩ := under_some h3 hd
      obtain ⟨_, -, k'⟩ := under_some h4 hd'
      exact .inr (.inr (.inr ((H.apart hs (H.up_under h3 h) (H.up_under h4 h')).mono k k')))
  have hr := P1804.roots_disjoint hd
  rcases under_root n with h1 | h1 <;> rcases under_root n' with h2 | h2
  · exact key _ h1 h2
  · exact .inr (.inr (.inr (hr.mono (under_some h1 hd).choose_spec.2 (under_some h2 hd').choose_spec.2)))
  · exact .inr (.inr (.inr (hr.symm.mono (under_some h1 hd).choose_spec.2 (under_some h2 hd').choose_spec.2)))
  · exact key _ h1 h2

/-- A name: a caller, a step or the start, inner or outer side, a place. -/
abbrev Name := S12.Address × Option ℕ × Bool × ℕ

/-- The slot v has the name q: on the rim of the caller, or made by a ring step on the inner (`true`) or outer side. -/
def nm (x : PalmSample) (q : Name) (v : ℕ) : Prop :=
  match q.2.1 with
  | none => q.2.2.1 = true ∧ ∃ d, mosaicCaller x q.1 = some d ∧ d.disk.boundary[q.2.2.2]? = some v
  | some t => ∃ z e s runs, mosaicState x q.1 t = some z ∧ (mosaicTrace x q.1)[t]? = some e ∧ e.step = .face s runs ∧
      if q.2.2.1 = true then e.child.boundary[q.2.2.2]? = some v else q.2.2.2 + 1 < runs.length ∧ e.after.disk.boundary[q.2.2.2]? = some v

/-- Names in use: only the rims of the roots count. -/
def Ok (c : FiniteChartCode) (q : Name) : Prop := q.1 ∈ callers c ∧ (q.2.1 = none → q.1 = [] ∨ q.1 = [0])

/-- What a new slot does. -/
structure New (x : PalmSample) (a : S12.Address) (t : ℕ) (v : ℕ) (d : TutteSide (ST1.representative x.2.1.1.1))
    (z : PeelState (ST1.representative x.2.1.1.1)) (e : PeelEvent (ST1.representative x.2.1.1.1)) (inner : Bool) : Prop where
  num : sideNumber d = v
  state : mosaicState x a t = some z
  event : (mosaicTrace x a)[t]? = some e
  here : d ∈ range z.disk.dart
  off : v ∉ z.disk.boundary
  side : if inner = true then v ∈ e.child.boundary ∧ d ∈ range e.child.dart else v ∈ e.after.disk.boundary ∧ d ∈ range e.after.disk.dart

theorem new_of {k : FanCaller (ST1.representative x.2.1.1.1)} (hk : mosaicCaller x a = some k) {t : ℕ} {o : Bool} {i v : ℕ} (h : nm x (a, some t, o, i) v) :
    ∃ d z e, New x a t v d z e o := by
  obtain ⟨z, e, s, runs, hz, he, hs, h1⟩ := h
  obtain ⟨z', hz', hv, hx, hsp, -⟩ := step_data hk he
  cases hz.symm.trans hz'
  dsimp only at h1 hz he
  cases o with
  | true =>
    simp only [ite_true] at h1
    have hm := List.mem_of_getElem? h1
    obtain ⟨d, hd, hn⟩ := P1647.slot_of hm
    refine ⟨d, z, e, hn, hz, he, hsp.child hd, ?_, by simp only [ite_true]; exact ⟨hm, hd⟩⟩
    exact P961.face_child_new hv (oldBoundary_of_subset hv.1.1 fun _ h => h) hs v hm
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h1
    have hm := List.mem_of_getElem? h1.2
    obtain ⟨d, hd, hn⟩ := P1647.slot_of hm
    refine ⟨d, z, e, hn, hz, he, hsp.after hd, ?_, by simp only [Bool.false_eq_true, ite_false]; exact ⟨hm, hd⟩⟩
    exact (P1646.new_slots hx hv.1.1 hv.2.1.1 (P1172.event_face hv hs) (P874.valid_pos hv.1) h1.2).2 h1.1

theorem self_old {k : FanCaller (ST1.representative x.2.1.1.1)} (hk : mosaicCaller x a = some k) : OldBoundary k.disk.boundary k.disk :=
  P866.old_at_self (P1921.disk_inj hk)

/-- A slot of the rim of a caller is not new in it or below it. -/
theorem New.off_rim {t v : ℕ} {d z e o} (N : New x a t v d z e o) {k} (hk : mosaicCaller x b = some k) (hu : Under b a) (hv : v ∈ k.disk.boundary)
    {k'} (hk' : mosaicCaller x a = some k') : False :=
  N.off (P1647.old_mem (P1648.old_run hk' (P1648.old_down hk (self_old hk) hu hk') N.state) hv ⟨d, N.here, N.num⟩)

theorem New.same (H : Half c x) (ha : a ∈ callers c) (ha' : a' ∈ callers c) {t t' v : ℕ} {d z e o d' z' e' o'} (N : New x a t v d z e o)
    (N' : New x a' t' v d' z' e' o') : a = a' ∧ t = t' ∧ o = o' := by
  obtain rfl : d = d' := P656.sideNumber_injective (N.num.trans N'.num.symm)
  obtain ⟨k, hk⟩ := H.caller _ ha
  obtain ⟨k', hk'⟩ := H.caller _ ha'
  -- later in the same caller
  have later : ∀ {a t t' d z e o z' e' o'} {k}, mosaicCaller x a = some k → New x a t v d z e o → New x a t' v d z' e' o' → t < t' → False := by
    intro a t t' d z e o z' e' o' k hk N N' h
    obtain ⟨z1, hz1, hv, -, -, hn⟩ := step_data hk N.event
    have hs := N.side
    cases o with
    | true =>
      simp only [ite_true] at hs
      exact Set.disjoint_left.1 (at_st hk h) (child_at hk N.event hs.2) ⟨z', N'.state, N'.here⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hs
      exact N'.off (P1647.old_mem (P1647.old_state hk h hn N'.state (P866.old_at_self hv.2.1.1)) hs.1 ⟨d, N'.here, N'.num⟩)
  -- below
  have below : ∀ {a t a' t' d z e o z' e' o'} {s : ℕ} {k k'}, mosaicCaller x a = some k → mosaicCaller x a' = some k' → New x a t v d z e o →
      New x a' t' v d z' e' o' → Under (child a s) a' → False := by
    intro a t a' t' d z e o z' e' o' s k k' hk hk' N N' hu
    obtain ⟨q, hq, hsub⟩ := under_some hu hk'
    obtain ⟨e1, k1, hk1, he1, h1, h2, h3, -⟩ := birth_data hq
    have hd : d ∈ nameDarts x (child a s) := hsub (st_sub hk' t' ⟨z', N'.state, N'.here⟩)
    rw [h2] at hd
    have hat := h3 hd
    obtain ⟨z1, hz1, hv, -, hsp, hn⟩ := step_data hk N.event
    obtain ⟨z2, hz2, -⟩ := step_data hk he1
    have hs := N.side
    rcases lt_trichotomy (birthStep x a s) t with h | h | h
    · exact Set.disjoint_left.1 (at_st hk h) hat ⟨z, N.state, N.here⟩
    · rw [h, N.event] at he1
      cases he1
      cases o with
      | true =>
        simp only [ite_true] at hs
        exact N'.off_rim hq hu (h1 ▸ hs.1) hk'
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hs
        exact Set.disjoint_left.1 hsp.disj hd hs.2
    · cases o with
      | true =>
        simp only [ite_true] at hs
        exact Set.disjoint_left.1 (at_disj hk h.ne) (child_at hk N.event hs.2) hat
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hs
        have h4 := P1648.old_child hk hz2 he1 (P1647.old_state hk h hn hz2 (P866.old_at_self hv.2.1.1))
        exact N'.off_rim hq hu (h1 ▸ P1647.old_mem h4 hs.1 ⟨d, hd, N.num⟩) hk'
  rcases H.nest ha ha' with rfl | ⟨s, h⟩ | ⟨s, h⟩ | h
  · rcases lt_trichotomy t t' with h | rfl | h
    · exact (later hk N N' h).elim
    · refine ⟨rfl, rfl, ?_⟩
      cases N.event.symm.trans N'.event
      obtain ⟨_, -, -, -, hsp, -⟩ := step_data hk N.event
      have h1 := N.side
      have h2 := N'.side
      cases o <;> cases o' <;> simp only [ite_true, Bool.false_eq_true, ite_false] at h1 h2
      · rfl
      · exact (Set.disjoint_left.1 hsp.disj h2.2 h1.2).elim
      · exact (Set.disjoint_left.1 hsp.disj h1.2 h2.2).elim
      · rfl
    · exact (later hk N' N h).elim
  · exact (below hk hk' N N' h).elim
  · exact (below hk' hk N' N h).elim
  · exact (Set.disjoint_left.1 h (st_sub hk t ⟨z, N.state, N.here⟩) (st_sub hk' t' ⟨z', N'.state, N'.here⟩)).elim

theorem get_inj {l : List ℕ} (h : l.Nodup) {i j v : ℕ} (hi : l[i]? = some v) (hj : l[j]? = some v) : i = j :=
  (h.getElem?_inj (List.getElem?_eq_some_iff.1 hi).1).1 (hi.trans hj.symm)

/-- **One slot, one name.** -/
theorem nm_unique (H : Half c x) {q q' : Name} {v : ℕ} (hq : Ok c q) (hq' : Ok c q') (h : nm x q v) (h' : nm x q' v) : q = q' := by
  obtain ⟨a, u, o, i⟩ := q
  obtain ⟨a', u', o', i'⟩ := q'
  obtain ⟨k, hk⟩ := H.caller _ hq.1
  obtain ⟨k', hk'⟩ := H.caller _ hq'.1
  dsimp only at hk hk'
  -- the rim of a root and a new slot
  have mixed : ∀ {a a' : S12.Address} {o' : Bool} {i i' t : ℕ} {k k'}, mosaicCaller x a = some k → mosaicCaller x a' = some k' → (a = [] ∨ a = [0]) →
      k.disk.boundary[i]? = some v → nm x (a', some t, o', i') v → False := by
    intro a a' o' i i' t k k' hk hk' hr h h'
    obtain ⟨d, z, e, N⟩ := new_of hk' h'
    have hm := List.mem_of_getElem? h
    obtain ⟨d', hd', hn⟩ := P1647.slot_of hm
    obtain rfl : d' = d := P656.sideNumber_injective (hn.trans N.num.symm)
    have h1 : d' ∈ nameDarts x a := by rw [nameDarts_eq hk]; exact hd'
    have h2 : d' ∈ nameDarts x a' := st_sub hk' t ⟨z, N.state, N.here⟩
    have hdis := P1804.roots_disjoint hk
    rcases under_root a' with hu | hu <;> rcases hr with rfl | rfl
    · exact N.off_rim hk hu hm hk'
    · exact Set.disjoint_left.1 hdis ((under_some hu hk').choose_spec.2 h2) h1
    · exact Set.disjoint_left.1 hdis h1 ((under_some hu hk').choose_spec.2 h2)
    · exact N.off_rim hk hu hm hk'
  cases u with
  | none =>
    obtain ⟨rfl, d, hd, h⟩ := h
    dsimp only at hd h
    cases hk.symm.trans hd
    cases u' with
    | none =>
      obtain ⟨rfl, d', hd', h'⟩ := h'
      dsimp only at hd' h'
      cases hk'.symm.trans hd'
      obtain ⟨s, hs, hn⟩ := P1647.slot_of (List.mem_of_getElem? h)
      obtain ⟨s', hs', hn'⟩ := P1647.slot_of (List.mem_of_getElem? h')
      obtain rfl := P656.sideNumber_injective (hn.trans hn'.symm)
      have hdis := P1804.roots_disjoint hk
      have h1 : s ∈ nameDarts x a := by rw [nameDarts_eq hk]; exact hs
      have h2 : s ∈ nameDarts x a' := by rw [nameDarts_eq hk']; exact hs'
      obtain rfl : a = a' := by
        rcases hq.2 rfl with e | e <;> rcases hq'.2 rfl with e' | e' <;> dsimp only at e e' <;> subst e <;> subst e'
        · rfl
        · exact (Set.disjoint_left.1 hdis h1 h2).elim
        · exact (Set.disjoint_left.1 hdis h2 h1).elim
        · rfl
      cases hk.symm.trans hk'
      rw [get_inj (P656.boundary_nodup _ (P1921.disk_inj hk)) h h']
    | some t' => exact (mixed hk hk' (hq.2 rfl) h h').elim
  | some t =>
    cases u' with
    | none =>
      obtain ⟨rfl, d', hd', h'⟩ := h'
      dsimp only at hd' h'
      cases hk'.symm.trans hd'
      exact (mixed hk' hk (hq'.2 rfl) h' h).elim
    | some t' =>
      obtain ⟨d, z, e, N⟩ := new_of hk h
      obtain ⟨d', z', e', N'⟩ := new_of hk' h'
      obtain ⟨rfl, rfl, rfl⟩ := N.same H hq.1 hq'.1 N'
      obtain ⟨z1, e1, s1, r1, -, he1, -, h1⟩ := h
      obtain ⟨z2, e2, s2, r2, -, he2, -, h2⟩ := h'
      dsimp only at he1 he2 h1 h2
      cases he1.symm.trans he2
      obtain ⟨z3, hz3, hv, hx, -, -⟩ := step_data hk he1
      cases o with
      | true =>
        simp only [ite_true] at h1 h2
        rw [get_inj (P656.boundary_nodup _ (P656.event_child_injective hv)) h1 h2]
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h1 h2
        rw [get_inj (P656.boundary_nodup _ hv.2.1.1) h1.2 h2.2]

theorem nm_fun {q : Name} {v v' : ℕ} (h : nm x q v) (h' : nm x q v') : v = v' := by
  obtain ⟨a, u, o, i⟩ := q
  cases u with
  | none =>
    obtain ⟨-, d, hd, h⟩ := h
    obtain ⟨-, d', hd', h'⟩ := h'
    cases hd.symm.trans hd'
    exact Option.some.inj (h.symm.trans h')
  | some t =>
    obtain ⟨z1, e1, s1, r1, -, he1, -, h1⟩ := h
    obtain ⟨z2, e2, s2, r2, -, he2, -, h2⟩ := h'
    cases he1.symm.trans he2
    split_ifs at h1 h2
    · exact Option.some.inj (h1.symm.trans h2)
    · exact Option.some.inj (h1.2.symm.trans h2.2)

theorem nm_side (H : Half c x) {q : Name} (hq : Ok c q) {v : ℕ} (h : nm x q v) : ∃ d : TutteSide (ST1.representative x.2.1.1.1), sideNumber d = v := by
  obtain ⟨a, u, o, i⟩ := q
  obtain ⟨k, hk⟩ := H.caller _ hq.1
  cases u with
  | none =>
    obtain ⟨-, d, -, h⟩ := h
    obtain ⟨s, -, hs⟩ := P1647.slot_of (List.mem_of_getElem? h)
    exact ⟨s, hs⟩
  | some t =>
    obtain ⟨d, z, e, N⟩ := new_of hk h
    exact ⟨d, N.num⟩

/-- **The labels of two maps correspond.** -/
theorem names_perm (H : Half c x) (H' : Half c y) : ∃ φ : Equiv.Perm ℕ, ∀ q, Ok c q → ∀ v v', nm x q v → nm y q v' → v' = φ v := by
  set ι := {p : ℕ × ℕ // ∃ q, Ok c q ∧ nm x q p.1 ∧ nm y q p.2}
  have hf : Function.Injective fun p : ι => p.1.1 := by
    rintro ⟨⟨v, v'⟩, q, hq, h1, h2⟩ ⟨⟨w, w'⟩, q', hq', h1', h2'⟩ h
    dsimp only at h h1 h2 h1' h2'
    subst h
    obtain rfl := nm_unique H hq hq' h1 h1'
    obtain rfl := nm_fun h2 h2'
    rfl
  have hg : Function.Injective fun p : ι => p.1.2 := by
    rintro ⟨⟨v, v'⟩, q, hq, h1, h2⟩ ⟨⟨w, w'⟩, q', hq', h1', h2'⟩ h
    dsimp only at h h1 h2 h1' h2'
    subst h
    obtain rfl := nm_unique H' hq hq' h2 h2'
    obtain rfl := nm_fun h1 h1'
    rfl
  have hfin : Finite ι := by
    have : Finite (range fun d : TutteSide (ST1.representative x.2.1.1.1) => sideNumber d) := Set.finite_range _
    refine Finite.of_injective (fun p : ι => (⟨p.1.1, by
      obtain ⟨q, hq, h, -⟩ := p.2
      exact nm_side H hq h⟩ : range fun d : TutteSide (ST1.representative x.2.1.1.1) => sideNumber d)) fun p p' h => hf (congrArg Subtype.val h)
  obtain ⟨φ, hφ⟩ := Equiv.Perm.exists_extending_pair (fun p : ι => p.1.1) (fun p : ι => p.1.2) hf hg
  exact ⟨φ, fun q hq v v' h h' => (hφ ⟨(v, v'), q, hq, h, h'⟩).symm⟩

end CriticalFK.P1984
