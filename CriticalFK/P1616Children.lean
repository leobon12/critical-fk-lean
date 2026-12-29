import CriticalFK.P1616Point

/-! P1616: corresponding steps of a route cut off corresponding callers; the survivors correspond; so do the
sorted lists of children. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1616
open I01 P594 S03 S08 P656 P1158

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop}

theorem same_direction (ht : Tape x x' ρ) {t t'} (hr : ρ (.inl t) (.inl t')) :
    physicalDirection x'.2.1 t' = physicalDirection x.2.1 t := by
  unfold physicalDirection loopSign
  rw [ht.loops t t' hr]

theorem outer_next {n : ℕ+} {M : ST1.Decorated n} {E : EmbeddedDisk M} (hE : P659.Located E) {a}
    (ha : boundaryDart E.filling.2 0 = some a) : tutteNext M (E.dart a) = .inl E.outerFlag := by
  cases hd : E.dart a with
  | inl t => exact ((show P490.Slot E.filling.2 a from ⟨0, ha⟩).uncrossed ((hE.cross a).2 ⟨t, hd⟩)).elim
  | inr q => simp [EmbeddedDisk.outerFlag, ha, hd, tutteNext]

theorem outer_zero {n : ℕ+} {M : ST1.Decorated n} {E : EmbeddedDisk M} (h : E.filling.1 = 0) :
    E.outerFlag = E.anchor := by
  unfold EmbeddedDisk.outerFlag
  cases hb : boundaryDart E.filling.2 0 with
  | none => rfl
  | some a => have := P490.pos_of_dart a; omega

theorem outer_direction (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) {E : ED x} {E' : ED x'}
    (hl : DiskLift D D' ρ E E') (hE : P659.Located E) (hE' : P659.Located E') (hp : 0 < E.filling.1) :
    physicalDirection x'.2.1 E'.outerFlag = physicalDirection x.2.1 E.outerFlag := by
  obtain ⟨a, ha⟩ := P490.bd_exists E.filling.2 hp 0
  obtain ⟨a', ha'⟩ := P490.bd_exists E'.filling.2 (hl.per ▸ hp) 0
  have h1 := h.next _ _ (hl.slots 0 a a' ha ha')
  rw [outer_next hE ha, outer_next hE' ha'] at h1
  exact same_direction ht h1

theorem boundary_nil {n : ℕ+} {M : ST1.Decorated n} {E : EmbeddedDisk M} (h : E.filling.1 = 0) : E.boundary = [] :=
  List.length_eq_zero_iff.1 ((boundary_length E).trans h)

theorem forall₂_rotate {α β : Type*} {R : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b) (n : ℕ) :
    List.Forall₂ R (a.rotate n) (b.rotate n) := by
  obtain ⟨l, rfl, rfl⟩ := P659.forall₂_pairs h
  rw [← List.map_rotate, ← List.map_rotate, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.2 fun p _ => p.2

theorem forall₂_filter {α β : Type*} {R : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b)
    {p : α → Prop} {q : β → Prop} [DecidablePred p] [DecidablePred q] (hpq : ∀ a b, R a b → (p a ↔ q b)) :
    List.Forall₂ R (a.filter (fun a => decide (p a))) (b.filter (fun b => decide (q b))) := by
  induction h with
  | nil => exact .nil
  | @cons a b as bs h _ ih =>
    by_cases hp : p a
    · rw [List.filter_cons_of_pos (by simpa using hp), List.filter_cons_of_pos (by simpa using (hpq _ _ h).1 hp)]
      exact .cons h ih
    · rw [List.filter_cons_of_neg (by simpa using hp),
        List.filter_cons_of_neg (by simpa using fun hq => hp ((hpq _ _ h).2 hq))]
      exact ih

theorem nil_iff {α β : Type*} {R : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b) :
    a = [] ↔ b = [] := by
  cases h <;> simp

theorem fresh_lift (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) {E : ED x} {E' : ED x'}
    (hl : DiskLift D D' ρ E E') (hE : P659.Located E) (hE' : P659.Located E') (pos : Bool)
    (h0 : E.filling.1 = 0 → pos = true →
      physicalDirection x'.2.1 E'.outerFlag = physicalDirection x.2.1 E.outerFlag) :
    CallerLift D D' ρ (freshCaller x.2.1 E pos) (freshCaller x'.2.1 E' pos) := by
  have hs : (freshCaller x'.2.1 E' pos).sourceIndex = (freshCaller x.2.1 E pos).sourceIndex := by
    have key : ∀ {p q : ℕ} {u v : ℝ}, p = q → u = v →
        ((cyclicSlot p u).map Fin.val).getD 0 = ((cyclicSlot q v).map Fin.val).getD 0 := by
      rintro p _ u _ rfl rfl; rfl
    unfold freshCaller
    dsimp only
    rcases Nat.eq_zero_or_pos E.filling.1 with hp | hp
    · simp [hl.per, hp, cyclicSlot]
    · have h1 : sourceSeed x'.2.1.2 E'.key = sourceSeed x.2.1.2 E.key :=
        (ht.births 1 (.inl rfl) _ _ (hl.keys hp) 0).symm
      exact key hl.per h1
  refine ⟨hl, hs, rfl, rfl, ?_, hl.boundary, fun hp => hl.keys hp, fun hp => ?_, ?_⟩
  · change List.Forall₂ _ (E.boundary.rotate (freshCaller x.2.1 E pos).sourceIndex)
      (E'.boundary.rotate (freshCaller x'.2.1 E' pos).sourceIndex)
    rw [hs]
    exact forall₂_rotate hl.boundary _
  · have hp : E.filling.1 = 0 := hp
    constructor
    · change E.boundary.rotate _ = []
      rw [boundary_nil hp]; simp
    · change E'.boundary.rotate _ = []
      rw [boundary_nil (hl.per.trans hp)]; simp
  · change (pos && _) = (pos && _)
    cases pos with
    | false => rfl
    | true =>
      refine congrArg _ ?_
      rcases Nat.eq_zero_or_pos E.filling.1 with hp | hp
      · exact h0 hp rfl
      · exact outer_direction h ht hl hE hE' hp

theorem mem_boundary {φ : Equiv.Perm ℕ} (hφ : ∀ i i', Lab ρ i i' → i' = φ i) {E : ED x} {E' : ED x'}
    (hl : DiskLift D D' ρ E E') {i i' : ℕ} (h : Lab ρ i i') : i ∈ E.boundary ↔ i' ∈ E'.boundary := by
  rw [lab_map hφ hl.boundary, hφ _ _ h]
  simp

theorem face_anchor {k : ℕ} {y : FiniteSample k} {z : PeelState (ST1.representative y.1.1)} (hz : P659.Located z.disk)
    {a : PeelEvent (ST1.representative y.1.1)} (ha : IsPeelEvent y z a) {s : F14.Side} {runs : List ℕ}
    (hs : a.step = .face s runs) (hp : a.child.filling.1 = 0) :
    Sum.inl a.child.anchor ∈ range z.disk.dart ∧ s = if physicalDirection y a.child.anchor then .right else .left := by
  have hm := ha.2.2.2.2
  rw [hs] at hm
  cases hi : a.instruction with
  | bridge s j paired => rw [hi] at hm; cases hm
  | face s' degree replacement coincide =>
    rw [hi] at hm
    exact anchor_on_ring hz ha.1 hp hm.2.2.1

variable {c : FC x} {c' : FC x'}

theorem inherited_pos {k : ℕ} {y : FiniteSample k} {c : FanCaller (ST1.representative y.1.1)} (hv : CallerValid c)
    {t : ℕ} (h : t ∈ c.eligible) : 0 < c.disk.filling.1 := by
  rw [← boundary_length]; exact List.length_pos_of_mem (hv.2.1 t h)

theorem detached_lift (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (hc : CallerLift D D' ρ c c')
    (hv : CallerValid (x := x.2.1) c) (hL : P659.Located c.disk) (hL' : P659.Located c'.disk) {a b}
    (ha : a ∈ callerTrace x.2.1 c) (hb : b ∈ callerTrace x'.2.1 c') (he : EventLift D D' ρ a b) :
    CallerLift D D' ρ (detachedCaller x.2.1 c a) (detachedCaller x'.2.1 c' b) := by
  obtain ⟨φ, hφ⟩ := h.names
  obtain ⟨z, hz, hza⟩ := P659.caller_event_located hL ha
  obtain ⟨z', hz', hzb⟩ := P659.caller_event_located hL' hb
  have hE := (P659.event_located hz hza).1
  have hE' := (P659.event_located hz' hzb).1
  cases hs : a.step with
  | face s runs =>
    have hs' := he.step.symm.trans hs
    simp only [detachedCaller, hs, hs']
    refine fresh_lift h ht he.child hE hE' true fun hp _ => ?_
    have hp' := he.child.per.trans hp
    have h1 := (face_anchor hz hza hs hp).2
    have h2 := (face_anchor hz' hzb hs' hp').2
    rw [outer_zero hp, outer_zero hp']
    rw [h1] at h2
    revert h2
    cases physicalDirection x.2.1 a.child.anchor <;> cases physicalDirection x'.2.1 b.child.anchor <;> simp
  | bridge s j =>
    have hs' := he.step.symm.trans hs
    have hf := forall₂_filter hc.eligible (p := (· ∈ a.child.boundary)) (q := (· ∈ b.child.boundary))
      fun i i' hi => mem_boundary hφ he.child hi
    simp only [detachedCaller, hs, hs']
    by_cases hn : c.eligible.filter (· ∈ a.child.boundary) = []
    · rw [ite_eq_left hn, ite_eq_left ((nil_iff hf).1 hn)]
      exact fresh_lift h ht he.child hE hE' false fun _ h => by cases h
    · rw [ite_eq_right hn, ite_eq_right fun h => hn ((nil_iff hf).2 h)]
      obtain ⟨t, htm⟩ := List.exists_mem_of_ne_nil _ hn
      have h1 := List.mem_filter.1 htm
      refine ⟨he.child, rfl, rfl, rfl, hc.rim, hf, fun _ => hc.pool (inherited_pos hv h1.1), fun hp => ?_, rfl⟩
      have h2 := of_decide_eq_true h1.2
      have hp : a.child.filling.1 = 0 := hp
      rw [boundary_nil hp] at h2
      cases h2

theorem continuation_lift (h : Outside x x' D D' ρ) {φ : Equiv.Perm ℕ} (hφ : ∀ i i', Lab ρ i i' → i' = φ i)
    (hc : CallerLift D D' ρ c c') (hv : CallerValid (x := x.2.1) c) {E : ED x} {E' : ED x'}
    (hl : DiskLift D D' ρ E E') (t u : ℕ) :
    Option.Rel (CallerLift D D' ρ)
      (if c.eligible.filter (fun v => v ≠ t ∧ v ∈ E.boundary) = [] then none else
        some ⟨E,c.poolKey,c.originalRim,c.eligible.filter (fun v => v ≠ t ∧ v ∈ E.boundary),
          E.boundary.idxOf u,false,false⟩)
      (if c'.eligible.filter (fun v => v ≠ φ t ∧ v ∈ E'.boundary) = [] then none else
        some ⟨E',c'.poolKey,c'.originalRim,c'.eligible.filter (fun v => v ≠ φ t ∧ v ∈ E'.boundary),
          E'.boundary.idxOf (φ u),false,false⟩) := by
  have hf := forall₂_filter hc.eligible (p := fun v => v ≠ t ∧ v ∈ E.boundary)
    (q := fun v => v ≠ φ t ∧ v ∈ E'.boundary) fun i i' hi => by
      rw [mem_boundary hφ hl hi, hφ _ _ hi, φ.injective.ne_iff]
  by_cases hn : c.eligible.filter (fun v => v ≠ t ∧ v ∈ E.boundary) = []
  · rw [ite_eq_left hn, ite_eq_left ((nil_iff hf).1 hn)]
    exact .none
  · rw [ite_eq_right hn, ite_eq_right fun h => hn ((nil_iff hf).2 h)]
    obtain ⟨v, hvm⟩ := List.exists_mem_of_ne_nil _ hn
    have h1 := List.mem_filter.1 hvm
    refine .some ⟨hl, ?_, rfl, rfl, hc.rim, hf, fun _ => hc.pool (inherited_pos hv h1.1), fun hp => ?_, rfl⟩
    · dsimp only
      rw [lab_map hφ hl.boundary, P659.idxOf_map_perm]
    · have h2 := (of_decide_eq_true h1.2).2
      have hp : E.filling.1 = 0 := hp
      rw [boundary_nil hp] at h2
      cases h2

theorem terminal_lift (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (hc : CallerLift D D' ρ c c')
    (hv : CallerValid (x := x.2.1) c) (hv' : CallerValid (x := x'.2.1) c')
    (hr : List.Forall₂ (EventLift D D' ρ) (callerTrace x.2.1 c) (callerTrace x'.2.1 c')) :
    Option.Rel (CallerLift D D' ρ) (terminalCaller x.2.1 c) (terminalCaller x'.2.1 c') := by
  obtain ⟨φ, hφ⟩ := h.names
  have hlast := P659.forall₂_last hr
  unfold terminalCaller
  rw [hc.target ht hφ hv hv']
  cases hT : c.target x.2.1 with
  | none => exact .none
  | some t =>
    have hp : 0 < c.disk.filling.1 := inherited_pos hv (target_spec hT).1
    simp only [Option.map_some, bind, Option.bind]
    cases hl : (callerTrace x.2.1 c).getLast? with
    | none =>
      cases hl' : (callerTrace x'.2.1 c').getLast? with
      | none =>
        simp only [Option.map_none, Option.getD_none]
        rw [hc.active hφ hv hp]
        exact continuation_lift h hφ hc hv hc.disk t c.active
      | some b => rw [hl, hl'] at hlast; cases hlast
    | some a =>
      cases hl' : (callerTrace x'.2.1 c').getLast? with
      | none => rw [hl, hl'] at hlast; cases hlast
      | some b =>
        rw [hl, hl'] at hlast
        cases hlast with
        | some he =>
          simp only [Option.map_some, Option.getD_some]
          rw [hφ _ _ he.frame.2.1]
          exact continuation_lift h hφ hc hv he.after t a.after.frame.active

/-- The caller d was cut off by a step of the route of c. -/
def IsDet {k : ℕ} (y : FiniteSample k) (c d : FanCaller (ST1.representative y.1.1)) : Prop :=
  ∃ e ∈ callerTrace y c, d = detachedCaller y c e

theorem terminal_not_det {k : ℕ} {y : FiniteSample k} {c d : FanCaller (ST1.representative y.1.1)}
    (hd : terminalCaller y c = some d) : ¬ IsDet y c d := by
  rintro ⟨e, he, hde⟩
  have hp : (callerChildren y c).Perm
      (((callerTrace y c).map (detachedCaller y c)) ++ (terminalCaller y c).toList) := List.mergeSort_perm _ _
  have h1 := (hp.pairwise_iff fun {a b} (h : P913.Apart a b) => Disjoint.symm h).1 (P913.children_split c).1
  have h2 := (List.pairwise_append.1 h1).2.2 _ (List.mem_map.2 ⟨e, he, rfl⟩) d (by rw [hd]; simp)
  rw [← hde] at h2
  have h3 : 0 < d.disk.filling.1 := by
    unfold terminalCaller at hd
    cases hT : c.target y with
    | none => simp [hT] at hd
    | some t =>
      simp only [hT, bind, Option.bind] at hd
      split_ifs at hd with hn
      cases hd
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hn
      rw [← boundary_length]
      exact List.length_pos_of_mem (of_decide_eq_true (List.mem_filter.1 hv).2).2
  obtain ⟨b, -⟩ := P490.bd_exists d.disk.filling.2 h3 0
  exact disjoint_left.1 h2 ⟨b, rfl⟩ ⟨b, rfl⟩

theorem children_lift (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (hc : CallerLift D D' ρ c c')
    (hv : CallerValid (x := x.2.1) c) (hv' : CallerValid (x := x'.2.1) c')
    (hL : P659.Located c.disk) (hL' : P659.Located c'.disk)
    (hr : List.Forall₂ (EventLift D D' ρ) (callerTrace x.2.1 c) (callerTrace x'.2.1 c')) :
    List.Forall₂ (fun d d' => CallerLift D D' ρ d d' ∧ (IsDet x.2.1 c d ↔ IsDet x'.2.1 c' d'))
      (callerChildren x.2.1 c) (callerChildren x'.2.1 c') := by
  refine P659.forall₂_sort (P659.forall₂_append ?_ ?_) _ _ ?_
  · exact P659.forall₂_map (P659.forall₂_members hr) _ _ fun a b he =>
      ⟨detached_lift h ht hc hv hL hL' he.1 he.2.1 he.2.2, iff_of_true ⟨a, he.1, rfl⟩ ⟨b, he.2.1, rfl⟩⟩
  · refine P659.option_rel_list (P659.option_rel_enrich (terminal_lift h ht hc hv hv' hr) ?_)
    exact fun a b ha hb hab => ⟨hab, iff_of_false (terminal_not_det ha) (terminal_not_det hb)⟩
  · intro a b a' b' hab hab'
    simp only [hab.1.disk.per, hab'.1.disk.per]

end CriticalFK.P1616
