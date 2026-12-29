import CriticalFK.P1617Step

/-! P1617: the pieces of the requests correspond one by one. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1617
open I01 S03 P656 P659 P1158

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop}

/-- Corresponding pieces: same numbers, corresponding states and steps; the owned darts and the triangles of the
cell are the same outside of D, and a piece which meets D (or D') owns the whole disk. -/
structure PL (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop) (p : MosaicPiece x) (p' : MosaicPiece x') : Prop where
  request : p'.request = p.request
  first : p'.first = p.first
  last : p'.last = p.last
  lo : p'.outerStart = p.outerStart
  hi : p'.outerStop = p.outerStop
  before : Option.Rel (StateLift D D' ρ) p.before p'.before
  after : Option.Rel (StateLift D D' ρ) p.after p'.after
  events : List.Forall₂ (EventLift D D' ρ) p.events p'.events
  owned : ∀ d d', ρ d d' → (d ∈ p.ownedDarts ↔ d' ∈ p'.ownedDarts)
  ownedD : ∀ d' ∈ rg D', d' ∈ p'.ownedDarts → rg D ⊆ p.ownedDarts
  cell : ∀ t t', ρ (.inl t) (.inl t') → (ctr x t ∈ p.cell ↔ ctr x' t' ∈ p'.cell)
  cellD : ∀ t', (.inl t' : Sd x') ∈ rg D' → ctr x' t' ∈ p'.cell → rg D ⊆ p.ownedDarts
  whole : ∀ t, ctr x t ∈ p.cell → full x t ⊆ p.cell
  whole' : ∀ t, ctr x' t ∈ p'.cell → full x' t ⊆ p'.cell
  hole : rg D ⊆ p.ownedDarts → ∀ t', (.inl t' : Sd x') ∈ rg D' → ctr x' t' ∈ p'.cell

theorem not_owned (h : Outside x x' D D' ρ) {Q : Prop} (hs : rg D ⊆ (∅ : Set (Sd x))) : Q := by
  obtain ⟨d, hd⟩ := P1616.disk_nonempty h.pos
  exact (hs hd).elim

theorem fresh_pl (h : Outside x x' D D' ρ) {a : S12.Address} {s s'} (hs : Option.Rel (StateLift D D' ρ) s s') :
    PL D D' ρ ⟨.fresh a, 0, 0, s, s, [], 0, 0⟩ ⟨.fresh a, 0, 0, s', s', [], 0, 0⟩ where
  request := rfl
  first := rfl
  last := rfl
  lo := rfl
  hi := rfl
  before := hs
  after := hs
  events := .nil
  owned _ _ _ := Iff.rfl
  ownedD _ _ h1 := h1.elim
  cell _ _ _ := Iff.rfl
  cellD _ _ h1 := h1.elim
  whole _ h1 := h1.elim
  whole' _ h1 := h1.elim
  hole h1 := not_owned h h1

theorem central_pl (h : Outside x x' D D' ρ) {t u : MosaicTime} {lo hi : ℕ} {s s'} (hs : Option.Rel (StateLift D D' ρ) s s')
    (hC : PanelLift D ρ (centralPanel x) (centralPanel x')) :
    PL D D' ρ ⟨.central t u, 0, 0, s, s, [], lo, hi⟩ ⟨.central t u, 0, 0, s', s', [], lo, hi⟩ where
  request := rfl
  first := rfl
  last := rfl
  lo := rfl
  hi := rfl
  before := hs
  after := hs
  events := .nil
  owned _ _ _ := Iff.rfl
  ownedD _ _ h1 := h1.elim
  cell _ _ hr := centre_slice.trans ((hC.mem h hr).trans centre_slice.symm)
  cellD _ h1 h2 := (hC.off h (centre_slice.1 h2) h1).elim
  whole _ h1 := full_slice h1
  whole' _ h1 := full_slice h1
  hole h1 := not_owned h h1

theorem terminal_pl (h : Outside x x' D D' ρ) {a : S12.Address} {t : MosaicTime} {l : ℕ} {z z'} (hs : StateLift D D' ρ z z') :
    PL D D' ρ ⟨.terminal a t, l, l, some z, some z, [], 0, 0⟩ ⟨.terminal a t, l, l, some z', some z', [], 0, 0⟩ where
  request := rfl
  first := rfl
  last := rfl
  lo := rfl
  hi := rfl
  before := .some hs
  after := .some hs
  events := .nil
  owned d d' hr := hs.disk.mem d d' hr
  ownedD _ h1 h2 := (around hs.disk h1 h2).1
  cell _ _ hr := (centre_disk hs.loc _).trans ((hs.disk.mem _ _ hr).trans (centre_disk hs.loc' _).symm)
  cellD _ h1 h2 := (around hs.disk h1 ((centre_disk hs.loc' _).1 h2)).1
  whole _ h1 := full_disk hs.loc h1
  whole' _ h1 := full_disk hs.loc' h1
  hole h1 _ h2 := by
    obtain ⟨d, hd⟩ := P1616.disk_nonempty h.pos
    exact (centre_disk hs.loc' _).2 ((inside h hs.disk hd (h1 hd)).2 h2)

section jump
variable {z : PeelState (rep x)} {z' : PeelState (rep x')} {e : PeelEvent (rep x)} {e' : PeelEvent (rep x')}
  (S : StepLift D D' ρ z e z' e')
include S

theorem StepLift.after : StateLift D D' ρ e.after e'.after :=
  ⟨S.lift.after, S.loc.2, S.loc'.2, fun _ => S.lift.frame.2.1⟩

/-- D is not on the edge of the step. -/
theorem StepLift.off (h : Outside x x' D D' ρ) {d} (hd : d ∈ rg D) (h1 : d ∈ rg z.disk) (h2 : d ∉ rg e.child)
    (h3 : d ∉ rg e.after.disk) : False := by
  rcases S.whole with hw | hw | hw
  · exact disjoint_left.1 hw h1 hd
  · exact h2 (hw hd)
  · exact h3 (hw hd)

theorem bridge_pl (h : Outside x x' D D' ρ) {a : S12.Address} {ε : ℚ} {j lo hi : ℕ} :
    PL D D' ρ ⟨.bridge a ε, j, j+1, some z, some e.after, [e], lo, hi⟩
      ⟨.bridge a ε, j, j+1, some z', some e'.after, [e'], lo, hi⟩ where
  request := rfl
  first := rfl
  last := rfl
  lo := rfl
  hi := rfl
  before := .some S.state
  after := .some S.after
  events := .cons S.lift .nil
  owned d d' hr := by
    simp only [MosaicPiece.ownedDarts, mem_ofPred_eq, Option.some.injEq, exists_eq_left', List.mem_singleton, forall_eq]
    exact and_congr (S.state.disk.mem d d' hr) (and_congr (not_congr (S.lift.child.mem d d' hr))
      (not_congr (S.lift.after.mem d d' hr)))
  ownedD d' h1 h2 := by
    simp only [MosaicPiece.ownedDarts, mem_ofPred_eq, Option.some.injEq, exists_eq_left', List.mem_singleton, forall_eq] at h2
    obtain ⟨h3, h4, h5⟩ := h2
    have h6 := (around S.state.disk h1 h3).1
    obtain ⟨d, hd⟩ := P1616.disk_nonempty h.pos
    refine (S.off h hd (h6 hd) (fun h7 => h4 ((inside h S.lift.child hd h7).2 h1))
      fun h7 => h5 ((inside h S.lift.after hd h7).2 h1)).elim
  cell _ _ _ := iff_of_false P874.edge_centre P874.edge_centre
  cellD _ _ h1 := (P874.edge_centre h1).elim
  whole _ h1 := (P874.edge_centre h1).elim
  whole' _ h1 := (P874.edge_centre h1).elim
  hole h1 := by
    obtain ⟨d, hd⟩ := P1616.disk_nonempty h.pos
    have h2 := h1 hd
    simp only [MosaicPiece.ownedDarts, mem_ofPred_eq, Option.some.injEq, exists_eq_left', List.mem_singleton, forall_eq] at h2
    exact (S.off h hd h2.1 h2.2.1 h2.2.2).elim

theorem face_pl (h : Outside x x' D D' ρ) {a : S12.Address} {ε : ℚ} {j lo hi : ℕ} :
    PL D D' ρ ⟨.face a ε, j, j+1, some z, some e.after, [e], lo, hi⟩
      ⟨.face a ε, j, j+1, some z', some e'.after, [e'], lo, hi⟩ where
  request := rfl
  first := rfl
  last := rfl
  lo := rfl
  hi := rfl
  before := .some S.state
  after := .some S.after
  events := .cons S.lift .nil
  owned _ _ _ := Iff.rfl
  ownedD _ _ h1 := h1.elim
  cell t t' hr := by
    change ctr x t ∈ (facePanel x.2.1 z e).slice 0 (facePanel x.2.1 z e).outer ↔
      ctr x' t' ∈ (facePanel x'.2.1 z' e').slice 0 (facePanel x'.2.1 z' e').outer
    rw [centre_slice, centre_slice, (S.panel h).outer]
    exact (S.panel h).mem h hr
  cellD _ h1 h2 := ((S.panel h).off h (centre_slice.1 h2) h1).elim
  whole _ h1 := full_slice h1
  whole' _ h1 := full_slice h1
  hole h1 := not_owned h h1

theorem chunk_pl (h : Outside x x' D D' ρ) {a : S12.Address} {ε : ℚ} {t u : MosaicTime} {j lo hi : ℕ} :
    PL D D' ρ ⟨.chunk a ε t u, j, j+1, some z, some e.after, [e], lo, hi⟩
      ⟨.chunk a ε t u, j, j+1, some z', some e'.after, [e'], lo, hi⟩ where
  request := rfl
  first := rfl
  last := rfl
  lo := rfl
  hi := rfl
  before := .some S.state
  after := .some S.after
  events := .cons S.lift .nil
  owned _ _ _ := Iff.rfl
  ownedD _ _ h1 := h1.elim
  cell _ _ hr := centre_slice.trans (((S.panel h).mem h hr).trans centre_slice.symm)
  cellD _ h1 h2 := ((S.panel h).off h (centre_slice.1 h2) h1).elim
  whole _ h1 := full_slice h1
  whole' _ h1 := full_slice h1
  hole h1 := not_owned h h1
end jump

/-! Sweeps. -/

/-- The sweep over the steps `l ≤ i < r`. -/
def swp (x : PalmSample) (a : S12.Address) (t u : MosaicTime) (l r : ℕ) : MosaicPiece x :=
  ⟨.sweep a t u, l, r, mosaicState x a l, mosaicState x a r, ((mosaicTrace x a).drop l).take (r-l), 0, 0⟩

theorem swp_event {a : S12.Address} {t u : MosaicTime} {l r i : ℕ} {e} :
    (swp x a t u l r).events[i]? = some e ↔ i < r - l ∧ (mosaicTrace x a)[l+i]? = some e := by
  simp only [swp, List.getElem?_take, List.getElem?_drop]
  split_ifs with h <;> simp [h]

theorem swp_owned {a : S12.Address} {t u : MosaicTime} {l r : ℕ} {d} : d ∈ (swp x a t u l r).ownedDarts ↔
    ∃ i e, i < r - l ∧ (mosaicTrace x a)[l+i]? = some e ∧ d ∈ rg e.child := by
  constructor
  · rintro ⟨e, he, hd⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 he
    obtain ⟨h1, h2⟩ := swp_event.1 hi
    exact ⟨i, e, h1, h2, hd⟩
  · rintro ⟨i, e, h1, h2, hd⟩
    exact ⟨e, List.mem_of_getElem? (swp_event.2 ⟨h1, h2⟩), hd⟩

theorem swp_before {a : S12.Address} {c} (hc : mosaicCaller x a = some c) {t u : MosaicTime} {l r i : ℕ} (hi : i < r - l) :
    (swp x a t u l r).eventBefore i = mosaicState x a (l+i) := by
  unfold MosaicPiece.eventBefore
  split_ifs with h0
  · subst h0; rfl
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have h5 : (swp x a t u l r).events[j]? = (mosaicTrace x a)[l+j]? := by
      simp only [swp, List.getElem?_take, List.getElem?_drop]
      exact ite_eq_left (by omega)
    rw [P874.requestState_eq hc, Nat.succ_sub_one, h5]
    simp [P874.stateAt, ← Nat.add_assoc]

theorem swp_cell {a : S12.Address} {c} (hc : mosaicCaller x a = some c) {t u : MosaicTime} {l r : ℕ} {q} :
    q ∈ (swp x a t u l r).cell ↔ ∃ i e, i < r - l ∧ (mosaicTrace x a)[l+i]? = some e ∧
      (q ∈ e.child.cell ∨ ∃ z, mosaicState x a (l+i) = some z ∧ q ∈ exposedOperation x.2.1 z e) := by
  have key : ∀ (i : ℕ) (e), i < r - l → ((q ∈ (((swp x a t u l r).eventBefore i).map
      (fun z => exposedOperation x.2.1 z e)).getD ∅) ↔
      ∃ z, mosaicState x a (l+i) = some z ∧ q ∈ exposedOperation x.2.1 z e) := by
    intro i e hi
    rw [swp_before hc hi]
    cases mosaicState x a (l+i) <;> simp
  constructor
  · intro h
    obtain ⟨⟨i, hi⟩, h⟩ := mem_iUnion.1 h
    obtain ⟨h1, h2⟩ := swp_event.1 (List.getElem?_eq_getElem hi)
    exact ⟨i, _, h1, h2, h.imp_right (key i _ h1).1⟩
  · rintro ⟨i, e, h1, h2, h⟩
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.1 (swp_event (t := t) (u := u) (r := r).2 ⟨h1, h2⟩)
    refine mem_iUnion.2 ⟨⟨i, hi⟩, ?_⟩
    subst he
    exact h.imp_right (key i _ h1).2

theorem forall₂_part {α β : Type*} {R : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b) (l n : ℕ) :
    List.Forall₂ R ((a.drop l).take n) ((b.drop l).take n) :=
  List.forall₂_take n (List.forall₂_drop l h)

theorem sweep_pl (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) {a : S12.Address} {c c'} (A : At D D' ρ a c c')
    {t u : MosaicTime} {l r : ℕ} : PL D D' ρ (swp x a t u l r) (swp x' a t u l r) where
  request := rfl
  first := rfl
  last := rfl
  lo := rfl
  hi := rfl
  before := A.state h ht l
  after := A.state h ht r
  events := forall₂_part A.traces l (r-l)
  owned d d' hr := by
    rw [swp_owned, swp_owned]
    constructor
    · rintro ⟨i, e, h1, h2, h3⟩
      obtain ⟨z, z', e', -, h4, -, S⟩ := A.step h ht h2
      exact ⟨i, e', h1, h4, (S.lift.child.mem d d' hr).1 h3⟩
    · rintro ⟨i, e', h1, h2, h3⟩
      obtain ⟨z, z', e, -, h4, -, S⟩ := A.step' h ht h2
      exact ⟨i, e, h1, h4, (S.lift.child.mem d d' hr).2 h3⟩
  ownedD d' h1 h2 d hd := by
    obtain ⟨i, e', h3, h4, h5⟩ := swp_owned.1 h2
    obtain ⟨z, z', e, -, h6, -, S⟩ := A.step' h ht h4
    exact swp_owned.2 ⟨i, e, h3, h6, (around S.lift.child h1 h5).1 hd⟩
  cell t t' hr := by
    rw [swp_cell A.fst, swp_cell A.snd]
    constructor
    · rintro ⟨i, e, h1, h2, h3⟩
      obtain ⟨z, z', e', h5, h4, h6, S⟩ := A.step h ht h2
      refine ⟨i, e', h1, h4, ?_⟩
      rcases h3 with h3 | ⟨w, h7, h3⟩
      · exact .inl ((centre_disk S.loc'.1 _).2 ((S.lift.child.mem _ _ hr).1 ((centre_disk S.loc.1 _).1 h3)))
      · obtain rfl := Option.some.inj (h5.symm.trans h7)
        refine .inr ⟨z', h6, (centre_exposed z' e').2 ?_⟩
        rw [(S.panel h).outer]
        exact ((S.panel h).mem h hr).1 ((centre_exposed z e).1 h3)
    · rintro ⟨i, e', h1, h2, h3⟩
      obtain ⟨z, z', e, h5, h4, h6, S⟩ := A.step' h ht h2
      refine ⟨i, e, h1, h4, ?_⟩
      rcases h3 with h3 | ⟨w, h7, h3⟩
      · exact .inl ((centre_disk S.loc.1 _).2 ((S.lift.child.mem _ _ hr).2 ((centre_disk S.loc'.1 _).1 h3)))
      · obtain rfl := Option.some.inj (h6.symm.trans h7)
        refine .inr ⟨z, h5, (centre_exposed z e).2 (((S.panel h).mem h hr).2 ?_)⟩
        rw [← (S.panel h).outer]
        exact (centre_exposed z' e').1 h3
  cellD t' h1 h2 d hd := by
    obtain ⟨i, e', h3, h4, h5⟩ := (swp_cell A.snd).1 h2
    obtain ⟨z, z', e, -, h6, h8, S⟩ := A.step' h ht h4
    rcases h5 with h5 | ⟨w, h7, h5⟩
    · exact swp_owned.2 ⟨i, e, h3, h6, (around S.lift.child h1 ((centre_disk S.loc'.1 _).1 h5)).1 hd⟩
    · obtain rfl := Option.some.inj (h8.symm.trans h7)
      exact ((S.panel h).off h ((centre_exposed z' e').1 h5) h1).elim
  whole t ht' y hy := by
    obtain ⟨i, e, h1, h2, h3⟩ := (swp_cell A.fst).1 ht'
    refine (swp_cell A.fst).2 ⟨i, e, h1, h2, ?_⟩
    rcases h3 with h3 | ⟨z, h4, h3⟩
    · exact .inl (full_disk (A.event_loc (List.mem_of_getElem? h2)).1 h3 hy)
    · exact .inr ⟨z, h4, full_exposed z e h3 hy⟩
  whole' t ht' y hy := by
    obtain ⟨i, e, h1, h2, h3⟩ := (swp_cell A.snd).1 ht'
    refine (swp_cell A.snd).2 ⟨i, e, h1, h2, ?_⟩
    rcases h3 with h3 | ⟨z, h4, h3⟩
    · exact .inl (full_disk (A.event_loc' (List.mem_of_getElem? h2)).1 h3 hy)
    · exact .inr ⟨z, h4, full_exposed z e h3 hy⟩
  hole h1 t' h2 := by
    obtain ⟨d, hd⟩ := P1616.disk_nonempty h.pos
    obtain ⟨i, e, h3, h4, h5⟩ := swp_owned.1 (h1 hd)
    obtain ⟨z, z', e', -, h6, -, S⟩ := A.step h ht h4
    exact (swp_cell A.snd).2 ⟨i, e', h3, h6,
      .inl ((centre_disk S.loc'.1 _).2 ((inside h S.lift.child hd h5).2 h2))⟩

end CriticalFK.P1617
