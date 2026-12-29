import CriticalFK.P1158Tree
import CriticalFK.P659Children
import CriticalFK.P1589Point

/-! P1766: the children of two corresponding callers correspond, if their routes do. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1766
open I01 S03 S08 S48 P656 P1158 P659

theorem forall₂_filter {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    (p : α → Bool) (q : β → Bool) (hpq : ∀ a b, R a b → p a = q b) : List.Forall₂ R (l.filter p) (l'.filter q) := by
  induction h with
  | nil => exact .nil
  | @cons a b as bs hab _ ih =>
    rw [List.filter_cons, List.filter_cons, hpq a b hab]
    split_ifs
    · exact .cons hab ih
    · exact ih

theorem forall₂_rotate {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') (i : ℕ) :
    List.Forall₂ R (l.rotate i) (l'.rotate i) := by
  rw [List.rotate_eq_drop_append_take_mod, List.rotate_eq_drop_append_take_mod, h.length_eq]
  exact P659.forall₂_append (List.forall₂_drop _ h) (List.forall₂_take _ h)

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop} {φ : Equiv.Perm ℕ}
  {c : FC x} {c' : FC x'}

/-- The loop around a disk of positive length is read at its slot 0. -/
theorem outer_direction (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) {E : ED x} {E' : ED x'} (hE : DiskLift D D' ρ E E')
    (hl : Located E) (hl' : Located E') (hp : 0 < E.filling.1) :
    physicalDirection x'.2.1 E'.outerFlag = physicalDirection x.2.1 E.outerFlag := by
  have key : ∀ {y : PalmSample} {F : ED y}, Located F → ∀ a, boundaryDart F.filling.2 0 = some a →
      tutteNext _ (F.dart a) = .inl F.outerFlag := by
    intro y F hF a ha
    cases hd : F.dart a with
    | inl t => exact ((show P490.Slot F.filling.2 a from ⟨0, ha⟩).uncrossed ((hF.cross a).2 ⟨t, hd⟩)).elim
    | inr q => simp only [EmbeddedDisk.outerFlag, ha, hd]; rfl
  obtain ⟨a, ha⟩ := P490.bd_exists E.filling.2 hp 0
  obtain ⟨a', ha'⟩ := P490.bd_exists E'.filling.2 (by rw [hE.per]; exact hp) 0
  have h1 := h.next _ _ (hE.slots 0 a a' ha ha')
  rw [key hl a ha, key hl' a' ha'] at h1
  have h2 := ht.loops _ _ h1
  unfold physicalDirection loopSign
  rw [h2]

theorem fresh_lift (ht : Tape x x' ρ) {E : ED x} {E' : ED x'} (hE : DiskLift D D' ρ E E') (pos : Bool)
    (hd : pos = true → physicalDirection x'.2.1 E'.outerFlag = physicalDirection x.2.1 E.outerFlag) :
    CallerLift D D' ρ (freshCaller x.2.1 E pos) (freshCaller x'.2.1 E' pos) := by
  have hs : (freshCaller x'.2.1 E' pos).sourceIndex = (freshCaller x.2.1 E pos).sourceIndex := by
    rcases Nat.eq_zero_or_pos E.filling.1 with h0 | h0
    · simp [freshCaller, hE.per, h0, cyclicSlot]
    · have h1 : sourceSeed x'.2.1.2 E'.key = sourceSeed x.2.1.2 E.key := (ht.births 1 (.inl rfl) _ _ (hE.keys h0) 0).symm
      simp [freshCaller, cyclicSlot, hE.per, h1]
  refine ⟨hE, hs, rfl, rfl, ?_, hE.boundary, fun h0 => hE.keys h0, fun h0 => ?_, ?_⟩
  · change List.Forall₂ (Lab ρ) (E.boundary.rotate (freshCaller x.2.1 E pos).sourceIndex)
      (E'.boundary.rotate (freshCaller x'.2.1 E' pos).sourceIndex)
    rw [hs]
    exact forall₂_rotate hE.boundary _
  · have h1 : E.boundary = [] := List.length_eq_zero_iff.1 ((boundary_length E).trans h0)
    have h2 : E'.boundary = [] := List.length_eq_zero_iff.1 ((boundary_length E').trans (hE.per.trans h0))
    constructor
    · change E.boundary.rotate _ = []; rw [h1]; simp
    · change E'.boundary.rotate _ = []; rw [h2]; simp
  · cases pos with
    | false => rfl
    | true => exact congrArg (true && ·) (hd rfl)

theorem mem_iff (hφ : ∀ i i', Lab ρ i i' → i' = φ i) {E : ED x} {E' : ED x'} (hE : DiskLift D D' ρ E E') {u u' : ℕ}
    (h : Lab ρ u u') : u ∈ E.boundary ↔ u' ∈ E'.boundary := by
  rw [lab_map hφ hE.boundary, hφ _ _ h]; simp

theorem nil_iff {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') : l = [] ↔ l' = [] := by
  cases h <;> simp

theorem detached_lift (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (hφ : ∀ i i', Lab ρ i i' → i' = φ i)
    (hc : CallerLift D D' ρ c c') (hv : CallerValid (x := x.2.1) c) (hl : Located c.disk) (hl' : Located c'.disk) {a a'}
    (ha : a ∈ callerTrace x.2.1 c) (ha' : a' ∈ callerTrace x'.2.1 c') (he : EventLift D D' ρ a a') :
    CallerLift D D' ρ (detachedCaller x.2.1 c a) (detachedCaller x'.2.1 c' a') := by
  have hp : 0 < c.disk.filling.1 := by
    have h1 : (c.target x.2.1).isSome := by
      by_contra hn
      rw [Option.not_isSome_iff_eq_none] at hn
      simp [callerTrace, hn] at ha
    have := target_perimeter hv h1; omega
  have hs := he.step
  have hf : List.Forall₂ (Lab ρ) (c.eligible.filter (· ∈ a.child.boundary)) (c'.eligible.filter (· ∈ a'.child.boundary)) :=
    forall₂_filter hc.eligible _ _ fun u u' hu => by simp only [mem_iff hφ he.child hu]
  obtain ⟨z, hz, hza⟩ := caller_event_located hl ha
  obtain ⟨z', hz', hza'⟩ := caller_event_located hl' ha'
  cases hst : a.step with
  | face s runs =>
    have hst' : a'.step = .face s runs := hs ▸ hst
    simp only [detachedCaller, hst, hst']
    refine fresh_lift ht he.child true fun _ => ?_
    rcases Nat.eq_zero_or_pos a.child.filling.1 with h0 | h0
    · have dir : ∀ {y : PalmSample} {z : PeelState (ST1.representative y.2.1.1.1)} {b}, Located z.disk → IsPeelEvent y.2.1 z b →
          b.step = .face s runs → b.child.filling.1 = 0 →
          s = if physicalDirection y.2.1 b.child.outerFlag then .right else .left := by
        intro y z b hz hb hs hp
        have hm := hb.2.2.2.2
        rw [hs] at hm
        cases hi : b.instruction with
        | bridge s j paired => rw [hi] at hm; cases hm
        | face s' degree replacement coincide =>
          rw [hi] at hm
          exact P1589.face_point_direction hz hb.1 (event_placed hz.toPlaced hb).2 hp hm.2.2.1
      have h1 := dir hz hza hst h0
      have h2 := dir hz' hza' hst' (he.child.per.trans h0)
      have h3 := h1.symm.trans h2
      revert h3
      cases physicalDirection x.2.1 a.child.outerFlag <;> cases physicalDirection x'.2.1 a'.child.outerFlag <;> simp
    · exact outer_direction h ht he.child (event_located hz hza).1 (event_located hz' hza').1 h0
  | bridge s j =>
    have hst' : a'.step = .bridge s j := hs ▸ hst
    simp only [detachedCaller, hst, hst']
    by_cases h0 : c.eligible.filter (· ∈ a.child.boundary) = []
    · rw [ite_eq_left h0, ite_eq_left ((nil_iff hf).1 h0)]
      exact fresh_lift ht he.child false fun h => by cases h
    · rw [ite_eq_right h0, ite_eq_right fun h1 => h0 ((nil_iff hf).2 h1)]
      refine ⟨he.child, rfl, rfl, rfl, hc.rim, hf, fun _ => hc.pool hp, fun h1 => absurd ?_ h0, rfl⟩
      have h2 : a.child.boundary = [] := List.length_eq_zero_iff.1 ((boundary_length _).trans h1)
      simp [h2]

theorem continue_lift (hφ : ∀ i i', Lab ρ i i' → i' = φ i) (hc : CallerLift D D' ρ c c') (hp : 0 < c.disk.filling.1)
    {E : ED x} {E' : ED x'} (hE : DiskLift D D' ρ E E') {t t' u u' : ℕ} (h1 : t' = φ t) (h2 : u' = φ u) :
    Option.Rel (CallerLift D D' ρ)
      (if c.eligible.filter (fun v => v ≠ t ∧ v ∈ E.boundary) = [] then none else
        some ⟨E, c.poolKey, c.originalRim, c.eligible.filter (fun v => v ≠ t ∧ v ∈ E.boundary), E.boundary.idxOf u, false, false⟩)
      (if c'.eligible.filter (fun v => v ≠ t' ∧ v ∈ E'.boundary) = [] then none else
        some ⟨E', c'.poolKey, c'.originalRim, c'.eligible.filter (fun v => v ≠ t' ∧ v ∈ E'.boundary), E'.boundary.idxOf u', false, false⟩) := by
  have hf : List.Forall₂ (Lab ρ) (c.eligible.filter (fun v => v ≠ t ∧ v ∈ E.boundary))
      (c'.eligible.filter (fun v => v ≠ t' ∧ v ∈ E'.boundary)) := by
    refine forall₂_filter hc.eligible _ _ fun v v' hv => ?_
    have h3 : v ≠ t ↔ v' ≠ t' := by rw [hφ _ _ hv, h1]; simp
    simp only [mem_iff hφ hE hv, h3]
  by_cases h0 : c.eligible.filter (fun v => v ≠ t ∧ v ∈ E.boundary) = []
  · rw [ite_eq_left h0, ite_eq_left ((nil_iff hf).1 h0)]; exact .none
  · rw [ite_eq_right h0, ite_eq_right fun h1 => h0 ((nil_iff hf).2 h1)]
    refine .some ⟨hE, ?_, rfl, rfl, hc.rim, hf, fun _ => hc.pool hp, fun h3 => absurd ?_ h0, rfl⟩
    · dsimp only
      rw [lab_map hφ hE.boundary, h2, idxOf_map_perm]
    · have h2 : E.boundary = [] := List.length_eq_zero_iff.1 ((boundary_length _).trans h3)
      simp [h2]

theorem terminal_lift (ht : Tape x x' ρ) (hφ : ∀ i i', Lab ρ i i' → i' = φ i) (hc : CallerLift D D' ρ c c')
    (hv : CallerValid (x := x.2.1) c) (hv' : CallerValid (x := x'.2.1) c')
    (hr : List.Forall₂ (EventLift D D' ρ) (callerTrace x.2.1 c) (callerTrace x'.2.1 c')) :
    Option.Rel (CallerLift D D' ρ) (terminalCaller x.2.1 c) (terminalCaller x'.2.1 c') := by
  have hlast := forall₂_last hr
  unfold terminalCaller
  rw [hc.target ht hφ hv hv']
  cases hg : c.target x.2.1 with
  | none => exact .none
  | some t =>
    have hp : 0 < c.disk.filling.1 := by have := target_perimeter hv (by simp [hg]); omega
    simp only [Option.map_some, bind, Option.bind]
    cases hl : (callerTrace x.2.1 c).getLast? with
    | none =>
      cases hl' : (callerTrace x'.2.1 c').getLast? with
      | none =>
        simp only [Option.map_none, Option.getD_none]
        exact continue_lift hφ hc hp hc.disk rfl (hc.active hφ hv hp)
      | some b => rw [hl, hl'] at hlast; cases hlast
    | some a =>
      cases hl' : (callerTrace x'.2.1 c').getLast? with
      | none => rw [hl, hl'] at hlast; cases hlast
      | some b =>
        rw [hl, hl'] at hlast
        cases hlast with
        | some he =>
          simp only [Option.map_some, Option.getD_some]
          exact continue_lift hφ hc hp he.after rfl (hφ _ _ he.frame.2.1)

theorem children_lift (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (hc : CallerLift D D' ρ c c')
    (hv : CallerValid (x := x.2.1) c) (hv' : CallerValid (x := x'.2.1) c') (hl : Located c.disk) (hl' : Located c'.disk)
    (hr : List.Forall₂ (EventLift D D' ρ) (callerTrace x.2.1 c) (callerTrace x'.2.1 c')) :
    List.Forall₂ (CallerLift D D' ρ) (callerChildren x.2.1 c) (callerChildren x'.2.1 c') := by
  obtain ⟨φ, hφ⟩ := h.names
  refine forall₂_sort (P659.forall₂_append (forall₂_map (forall₂_members hr) _ _ fun a b he =>
    detached_lift h ht hφ hc hv hl hl' he.1 he.2.1 he.2.2) (option_rel_list (terminal_lift ht hφ hc hv hv' hr))) _ _ ?_
  intro a b a' b' hab hab'
  simp only [hab.disk.per, hab'.disk.per]

end CriticalFK.P1766
