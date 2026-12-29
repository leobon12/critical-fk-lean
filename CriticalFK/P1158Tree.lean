import CriticalFK.P1158Volume
import CriticalFK.P659Birth
import CriticalFK.P659Targets

/-! P1158: the finite tree without the disk at l is read from the outside. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1158
open I01 P594 S03 P656

/-- Callers at incomparable addresses have no common dart. -/
theorem callers_apart {x : PalmSample} {a l : S12.Address} {c d} (hc : finiteCaller x a = some c)
    (hd : finiteCaller x l = some d) (h1 : ¬ l <+: a) (h2 : ¬ Above a l) :
    Disjoint (range c.disk.dart) (range d.disk.dart) := by
  unfold finiteCaller at hc hd
  simp only [bind, Option.bind_eq_some_iff] at hc hd
  obtain ⟨pair, hp, hc⟩ := hc
  obtain ⟨pair', hp', hd⟩ := hd
  obtain rfl : pair = pair' := Option.some.inj (hp.symm.trans hp')
  -- two descendants of one caller
  have one : ∀ (b m : List ℕ) (g : FanCaller (ST1.representative x.2.1.1.1)) {e f}, ¬ b <+: m → ¬ m <+: b →
      descendCaller x.2.1 g b = some e → descendCaller x.2.1 g m = some f →
      Disjoint (range e.disk.dart) (range f.disk.dart) := by
    intro b m g e f h1 h2 he hf
    set n := min b.length m.length
    rw [← List.take_append_drop n b, descend_append, Option.bind_eq_some_iff] at he
    rw [← List.take_append_drop n m, descend_append, Option.bind_eq_some_iff] at hf
    obtain ⟨e', he', he⟩ := he
    obtain ⟨f', hf', hf⟩ := hf
    have hne : b.take n ≠ m.take n := by
      intro h
      rcases le_total b.length m.length with hl | hl
      · refine h1 ⟨m.drop n, ?_⟩
        have : b.take n = b := List.take_of_length_le (by omega)
        rw [← this, h, List.take_append_drop]
      · refine h2 ⟨b.drop n, ?_⟩
        have : m.take n = m := List.take_of_length_le (by omega)
        rw [← this, ← h, List.take_append_drop]
    have hap := P913.descend_apart (x := x.2.1) (b.take n) (m.take n) (by simp [n]) hne he' hf'
    exact Disjoint.mono (P913.descend_subset (x := x.2.1) _ he) (P913.descend_subset (x := x.2.1) _ hf) hap
  -- the two sides of the central ring
  have two : Disjoint (range pair.1.dart) (range pair.2.dart) := by
    unfold embeddedCut at hp
    simp only [bind, Option.bind_eq_some_iff] at hp
    obtain ⟨q, -, hp⟩ := hp
    split_ifs at hp with he
    cases hp
    refine disjoint_left.2 ?_
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    simpa using he.choose.symm.injective hb
  rcases a with _ | ⟨_ | i, a⟩ <;> rcases l with _ | ⟨_ | j, l⟩
  · exact absurd List.prefix_rfl h1
  · cases hc
    exact two.mono_right (P913.descend_subset (x := x.2.1) l hd)
  · exact absurd (.inl ⟨rfl, by simp, by simp⟩) h2
  · exact absurd List.nil_prefix h1
  · refine one a l _ (fun h => h2 (.inr ⟨by simp, (List.cons_prefix_cons.2 ⟨rfl, h⟩), fun he => ?_⟩))
      (fun h => h1 (List.cons_prefix_cons.2 ⟨rfl, h⟩)) hc hd
    exact h1 (he ▸ List.prefix_rfl)
  · exact Disjoint.mono (P913.descend_subset (x := x.2.1) a hc)
      (P913.descend_subset (x := x.2.1) (j :: l) hd) two.symm
  · exact absurd List.nil_prefix h1
  · exact Disjoint.mono (P913.descend_subset (x := x.2.1) (i :: a) hc)
      (P913.descend_subset (x := x.2.1) l hd) two
  · have e1 : ∀ {u v : List ℕ} {i j : ℕ}, i :: u <+: j :: v → (i + 1) :: u <+: (j + 1) :: v := fun h => by
      obtain ⟨h3, h4⟩ := List.cons_prefix_cons.1 h
      exact List.cons_prefix_cons.2 ⟨by rw [h3], h4⟩
    refine one (i :: a) (j :: l) _ (fun h => h2 (.inr ⟨by simp, e1 h, fun he => ?_⟩)) (fun h => h1 (e1 h)) hc hd
    exact h1 (he ▸ List.prefix_rfl)

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop}

theorem Outside.names (h : Outside x x' D D' ρ) :
    ∃ φ : Equiv.Perm ℕ, ∀ i i', Lab ρ i i' → i' = φ i := by
  have hi : ∀ p q : {p : Sd x × Sd x' // ρ p.1 p.2}, p.1.1 = q.1.1 ↔ p.1.2 = q.1.2 := fun p q =>
    h.one _ _ _ _ p.2 q.2
  obtain ⟨φ, hφ⟩ := Equiv.Perm.exists_extending_pair
    (fun p : {p : Sd x × Sd x' // ρ p.1 p.2} => sideNumber p.1.1) (fun p => sideNumber p.1.2)
    (fun p q hpq => by
      have h1 := sideNumber_injective hpq
      exact Subtype.ext (Prod.ext h1 ((hi p q).1 h1)))
    (fun p q hpq => by
      have h1 := sideNumber_injective hpq
      exact Subtype.ext (Prod.ext ((hi p q).2 h1) h1))
  refine ⟨φ, ?_⟩
  rintro _ _ ⟨a, a', h1, rfl, rfl⟩
  exact (hφ ⟨(a,a'),h1⟩).symm

theorem lab_map {φ : Equiv.Perm ℕ} (hφ : ∀ i i', Lab ρ i i' → i' = φ i) {l l' : List ℕ}
    (h : List.Forall₂ (Lab ρ) l l') : l' = l.map φ := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, ← hφ _ _ h, ← ih]

theorem DiskLift.boundary {E : ED x} {E' : ED x'} (h : DiskLift D D' ρ E E') :
    List.Forall₂ (Lab ρ) E.boundary E'.boundary := by
  rcases Nat.eq_zero_or_pos E.filling.1 with hp | hp
  · have h1 : E.boundary = [] := List.length_eq_zero_iff.1 ((boundary_length E).trans hp)
    have h2 : E'.boundary = [] := List.length_eq_zero_iff.1 ((boundary_length E').trans (h.per.trans hp))
    rw [h1, h2]; exact .nil
  · have hp' : 0 < E'.filling.1 := by rw [h.per]; exact hp
    rw [boundary_eq_map E hp, boundary_eq_map E' hp', h.per, List.forall₂_map_left_iff,
      List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun i _ =>
      ⟨_, _, h.slots i _ _ (slotDart_spec E hp i) (slotDart_spec E' hp' i), rfl, rfl⟩

theorem DiskLift.keys {E : ED x} {E' : ED x'} (h : DiskLift D D' ρ E E') (hp : 0 < E.filling.1) :
    KeyLift ρ E.key E'.key := by
  refine ⟨if E.blue then 1 else 0, E.boundary, E'.boundary, by split_ifs <;> simp, ?_, h.boundary, ?_, ?_⟩
  · intro h0
    have := boundary_length E
    rw [h0] at this
    simp at this; omega
  · unfold EmbeddedDisk.key
    rw [ite_eq_right (show ¬ E.filling.1 = 0 by omega)]
  · unfold EmbeddedDisk.key
    rw [ite_eq_right (show ¬ E'.filling.1 = 0 by rw [h.per]; omega), h.blue]

theorem finiteCaller_valid {a : S12.Address} {c} (h : finiteCaller x a = some c) :
    CallerValid (x := x.2.1) c := by
  unfold finiteCaller at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨pair, hp, h⟩ := h
  have hi := P505.embeddedCut_injective _ hp
  rcases a with _ | ⟨_ | i, a⟩
  · cases h; exact fresh_valid (x := x.2.1) _ hi.1 true
  · exact descend_valid (x := x.2.1) a (fresh_valid (x := x.2.1) _ hi.2 true) h
  · exact descend_valid (x := x.2.1) (i :: a) (fresh_valid (x := x.2.1) _ hi.1 true) h

variable {φ : Equiv.Perm ℕ} {c : FC x} {c' : FC x'}

theorem CallerLift.targetAt (h : CallerLift D D' ρ c c') (ht : Tape x x' ρ)
    (hφ : ∀ i i', Lab ρ i i' → i' = φ i) (j : ℕ) :
    c'.targetAt x'.2.1 j = (c.targetAt x.2.1 j).map φ := by
  rcases Nat.eq_zero_or_pos c.disk.filling.1 with hp | hp
  · obtain ⟨h1, h2⟩ := h.rimless hp
    simp [FanCaller.targetAt, h1, h2, cyclicSlot]
  · have hr := lab_map hφ h.rim
    have hs : targetSeed x'.2.1.2 c'.poolKey j = targetSeed x.2.1.2 c.poolKey j :=
      (ht.births 2 (.inr rfl) _ _ (h.pool hp) j).symm
    unfold FanCaller.targetAt
    rw [hr, List.length_map, hs]
    cases cyclicSlot c.originalRim.length (targetSeed x.2.1.2 c.poolKey j) with
    | none => rfl
    | some i => simp

theorem CallerLift.active (h : CallerLift D D' ρ c c') (hφ : ∀ i i', Lab ρ i i' → i' = φ i)
    (hv : CallerValid (x := x.2.1) c) (hp : 0 < c.disk.filling.1) : c'.active = φ c.active := by
  have hb := lab_map hφ h.disk.boundary
  have hi : c.sourceIndex < c.disk.boundary.length := by
    rw [boundary_length]; exact hv.2.2.resolve_right (by omega)
  unfold FanCaller.active
  rw [h.source, hb, List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

theorem CallerLift.target (h : CallerLift D D' ρ c c') (ht : Tape x x' ρ)
    (hφ : ∀ i i', Lab ρ i i' → i' = φ i) (hv : CallerValid (x := x.2.1) c)
    (hv' : CallerValid (x := x'.2.1) c') : c'.target x'.2.1 = (c.target x.2.1).map φ := by
  rcases Nat.eq_zero_or_pos c.disk.filling.1 with hp | hp
  · rw [P659.target_zero hv hp, P659.target_zero hv' (h.disk.per.trans hp)]; rfl
  have he : (fun j => ∃ t, c'.targetAt x'.2.1 j = some t ∧ t ∈ c'.eligible ∧ t ≠ c'.active) =
      fun j => ∃ t, c.targetAt x.2.1 j = some t ∧ t ∈ c.eligible ∧ t ≠ c.active := by
    funext j
    rw [h.targetAt ht hφ, lab_map hφ h.eligible, h.active hφ hv hp]
    refine propext ⟨?_, ?_⟩
    · rintro ⟨t, ht, hm, hne⟩
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 ht
      exact ⟨u, hu, by simpa using hm, fun hh => hne (congrArg φ hh)⟩
    · rintro ⟨t, ht, hm, hne⟩
      exact ⟨φ t, by simp [ht], List.mem_map.2 ⟨t, hm, rfl⟩, fun hh => hne (φ.injective hh)⟩
  unfold FanCaller.target
  simp only [he]
  split_ifs with hex
  · exact h.targetAt ht hφ _
  · rfl

theorem CallerLift.frame (h : CallerLift D D' ρ c c') (hφ : ∀ i i', Lab ρ i i' → i' = φ i)
    (hp : 0 < c.disk.filling.1) (t : ℕ) :
    (frameAt c'.disk.boundary c'.sourceIndex (c'.disk.boundary.idxOf (φ t))).lengths =
      (frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)).lengths := by
  rw [lab_map hφ h.disk.boundary, h.source, P659.idxOf_map_perm,
    P659.frameAt_map (by rw [boundary_length]; exact hp)]
  simp [P659.frameMap, S08.SlotFrame.lengths]

theorem frames_eq {l : List (PeelEvent (ST1.representative x.2.1.1.1))}
    {l' : List (PeelEvent (ST1.representative x'.2.1.1.1))} (h : List.Forall₂ (EventLift D D' ρ) l l') :
    l'.map (·.after.frame.lengths) = l.map (·.after.frame.lengths) := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    rw [List.map_cons, List.map_cons, ih]
    obtain ⟨-, -, h1, h2⟩ := h.frame
    simp only [S08.SlotFrame.lengths, h1.length_eq, h2.length_eq]

theorem CallerLift.path (h : CallerLift D D' ρ c c') (ht : Tape x x' ρ)
    (hφ : ∀ i i', Lab ρ i i' → i' = φ i) (hv : CallerValid (x := x.2.1) c)
    (hv' : CallerValid (x := x'.2.1) c')
    (hr : List.Forall₂ (EventLift D D' ρ) (callerTrace x.2.1 c) (callerTrace x'.2.1 c')) (P : ℝ) :
    callerPath x'.2.1 c' P = callerPath x.2.1 c P := by
  have h1 : (frameAt c'.disk.boundary c'.sourceIndex
        (c'.disk.boundary.idxOf ((c'.target x'.2.1).getD c'.active))).lengths =
      (frameAt c.disk.boundary c.sourceIndex
        (c.disk.boundary.idxOf ((c.target x.2.1).getD c.active))).lengths := by
    rcases Nat.eq_zero_or_pos c.disk.filling.1 with hp | hp
    · have b1 : c.disk.boundary = [] := List.length_eq_zero_iff.1 ((boundary_length _).trans hp)
      have b2 : c'.disk.boundary = [] :=
        List.length_eq_zero_iff.1 ((boundary_length _).trans (h.disk.per.trans hp))
      rw [b1, b2, h.source]
      simp
    · have h2 : (c'.target x'.2.1).getD c'.active = φ ((c.target x.2.1).getD c.active) := by
        rw [h.target ht hφ hv hv', h.active hφ hv hp]
        cases c.target x.2.1 <;> rfl
      rw [h2, h.frame hφ hp]
  unfold callerPath
  simp only [h1, frames_eq hr]

/-- The node of a caller, without its area. -/
theorem CallerLift.node (h : CallerLift D D' ρ c c') (ht : Tape x x' ρ)
    (hφ : ∀ i i', Lab ρ i i' → i' = φ i) (hv : CallerValid (x := x.2.1) c)
    (hv' : CallerValid (x := x'.2.1) c')
    (hr : List.Forall₂ (EventLift D D' ρ) (callerTrace x.2.1 c) (callerTrace x'.2.1 c'))
    (b : ℕ) (P unit : ℝ) (s : ℝ≥0∞) :
    setArea s (.inr (callerNode x'.2.1 c' b P unit)) = setArea s (.inr (callerNode x.2.1 c b P unit)) := by
  have hs : (if c'.fresh ∧ 0 < c'.disk.filling.1 then sourceSeed x'.2.1.2 c'.disk.key else 0) =
      if c.fresh ∧ 0 < c.disk.filling.1 then sourceSeed x.2.1.2 c.disk.key else 0 := by
    rw [h.fresh, h.disk.per]
    split_ifs with hc
    · exact (ht.births 1 (.inl rfl) _ _ (h.disk.keys hc.2) 0).symm
    · rfl
  have hb := lab_map hφ h.disk.boundary
  have hl := hr.length_eq
  have h1 : (fun j => match c'.targetAt x'.2.1 j with
      | none => (.inl () : Unit ⊕ ℝ)
      | some slot => .inr ((c'.disk.boundary.idxOf slot : ℝ) / c'.disk.filling.1)) =
      fun j => match c.targetAt x.2.1 j with
      | none => .inl ()
      | some slot => .inr ((c.disk.boundary.idxOf slot : ℝ) / c.disk.filling.1) := by
    funext j
    rw [h.targetAt ht hφ, h.disk.per, hb]
    cases c.targetAt x.2.1 j with
    | none => rfl
    | some t => simp [P659.idxOf_map_perm]
  have h2 : (fun j : ℕ => match c'.targetAt x'.2.1 j.unpair.1, c'.targetAt x'.2.1 j.unpair.2 with
      | some s, some t => (.inr (if c'.disk.boundary.idxOf s ≤ c'.disk.boundary.idxOf t then 0 else 1) : Unit ⊕ ℕ)
      | _, _ => .inl ()) =
      fun j : ℕ => match c.targetAt x.2.1 j.unpair.1, c.targetAt x.2.1 j.unpair.2 with
      | some s, some t => .inr (if c.disk.boundary.idxOf s ≤ c.disk.boundary.idxOf t then 0 else 1)
      | _, _ => .inl () := by
    funext j
    rw [h.targetAt ht hφ, h.targetAt ht hφ, hb]
    cases c.targetAt x.2.1 j.unpair.1 <;> cases c.targetAt x.2.1 j.unpair.2 <;>
      simp [P659.idxOf_map_perm]
  simp only [setArea, callerNode, Sum.map_inr, h.positive, h.direction, hs, ← hl,
    h.path ht hφ hv hv' hr P]
  refine congrArg Sum.inr ?_
  iterate 7 refine congrArg (Prod.mk _) ?_
  exact Prod.ext h1 h2

end CriticalFK.P1158
