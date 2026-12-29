import CriticalFK.P1615Ring

/-! P1615: the decomposition of a disk at its root, a bridge or a ring, corresponds in two maps with the same
outside, if D lies in one of the two pieces. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1615
open I01 S03 S08 S48 P490 P656 P659 P1158 F14

/-- A disk with the invariants of the peeling, with at least two slots. -/
structure Good {y : PalmSample} (T : ED y) : Prop where
  inj : Function.Injective T.dart
  loc : Located T
  two : 2 ≤ T.filling.1

structure BrDec {y : PalmSample} (T A B : ED y)
    (e : BridgeDart A.filling.2 B.filling.2 ≃ DiskDart T.filling.2) : Prop where
  join : BJoin A.filling.2 B.filling.2 T.filling e
  per : A.filling.1 + B.filling.1 + 2 = T.filling.1
  left : ∀ a, A.dart a = T.dart (e (.inl (.inl a)))
  right : ∀ a, B.dart a = T.dart (e (.inl (.inr a)))
  blueA : A.blue = T.blue
  blueB : B.blue = T.blue

structure FcDec {y : PalmSample} (T A B : ED y) (s : Side) (runs : List ℕ)
    (e : FaceDart A.filling.2 B.filling.2 (runWord s runs).length ≃ DiskDart T.filling.2) : Prop where
  join : FJoin A.filling.2 B.filling.2 (runWord s runs) T.filling e
  pos : 0 < runs.length
  inner : A.filling.1 = runs.sum
  per : B.filling.1 + 2 = T.filling.1 + runs.length
  left : ∀ a, A.dart a = T.dart (e (.inl (.inl (.inl a))))
  right : ∀ a, B.dart a = T.dart (e (.inl (.inl (.inr a))))
  blueA : A.blue = !T.blue
  blueB : B.blue = T.blue

section one
variable {y : PalmSample} {T A B : ED y}

theorem loc_piece (hT : Located T) {C : ED y} {f : DiskDart C.filling.2 → DiskDart T.filling.2}
    (hf : ∀ a, C.dart a = T.dart (f a)) (hs : Sub T.filling ⟨C.filling,f⟩) {b : Bool} (hb : b = C.blue)
    (hp : Placed (inPiece T ⟨C.filling,f⟩ C.anchor b)) : Located C :=
  located_of_sub hT (inPiece_eq (fun a => (hf a).symm) hb ▸ hp) hs hf

theorem BrDec.parts {e} (hT : Good T) (h : BrDec T A B e) :
    Parts T A B {a | ∃ b, a = T.dart (e (.inr b))} where
  inP a b hab := by rw [h.left, h.left] at hab; simpa using e.injective (hT.inj hab)
  inQ a b hab := by rw [h.right, h.right] at hab; simpa using e.injective (hT.inj hab)
  locP := loc_piece hT.loc h.left (bridge_sub_left h.join h.per) h.blueA.symm
    (placed_bridge_left hT.loc.toPlaced h.join h.per _)
  locQ := loc_piece hT.loc h.right (bridge_sub_right h.join h.per) h.blueB.symm
    (placed_bridge_right hT.loc.toPlaced h.join h.per _)
  mem a := by
    constructor
    · rintro ⟨b, rfl⟩
      obtain ⟨(u | u) | u, rfl⟩ := e.surjective b
      · exact .inl ⟨u, h.left u⟩
      · exact .inr (.inl ⟨u, h.right u⟩)
      · exact .inr (.inr ⟨u, rfl⟩)
    · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩)
      · exact ⟨_, (h.left u).symm⟩
      · exact ⟨_, (h.right u).symm⟩
      · exact ⟨_, rfl⟩
  pq := disjoint_left.2 (by
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    rw [h.left, h.right] at hv; simpa using e.injective (hT.inj hv))
  px := disjoint_left.2 (by
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    rw [h.left] at hv; simpa using e.injective (hT.inj hv))
  qx := disjoint_left.2 (by
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    rw [h.right] at hv; simpa using e.injective (hT.inj hv))

theorem FcDec.rw {s runs e} (hT : Good T) (h : FcDec T A B s runs e) :
    RW A.filling.2 B.filling.2 (runWord s runs) :=
  run_RW _ _ s h.pos h.inner (by have := h.per; have := hT.two; omega)

theorem FcDec.per' {s runs e} (h : FcDec T A B s runs e) :
    B.filling.1 + 2 = T.filling.1 + ct (runWord s runs) true (runWord s runs).length := by
  rw [run_true]; exact h.per

theorem FcDec.parts {s runs e} (hT : Good T) (h : FcDec T A B s runs e) :
    Parts T A B {a | (∃ b, a = T.dart (e (.inl (.inr b)))) ∨ ∃ z, a = T.dart (e (.inr z))} where
  inP a b hab := by rw [h.left, h.left] at hab; simpa using e.injective (hT.inj hab)
  inQ a b hab := by rw [h.right, h.right] at hab; simpa using e.injective (hT.inj hab)
  locP := loc_piece hT.loc h.left (face_sub_inner (h.rw hT) h.join h.per') h.blueA.symm
    (placed_face_inner hT.loc.toPlaced (h.rw hT) h.join h.per' (by have := hT.two; omega) _)
  locQ := loc_piece hT.loc h.right (face_sub_outer (h.rw hT) h.join h.per') h.blueB.symm
    (placed_face_outer hT.loc.toPlaced (h.rw hT) h.join h.per' (by have := hT.two; omega) _)
  mem a := by
    constructor
    · rintro ⟨b, rfl⟩
      obtain ⟨((u | u) | u) | u, rfl⟩ := e.surjective b
      · exact .inl ⟨u, h.left u⟩
      · exact .inr (.inl ⟨u, h.right u⟩)
      · exact .inr (.inr (.inl ⟨u, rfl⟩))
      · exact .inr (.inr (.inr ⟨u, rfl⟩))
    · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩)
      · exact ⟨_, (h.left u).symm⟩
      · exact ⟨_, (h.right u).symm⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  pq := disjoint_left.2 (by
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    rw [h.left, h.right] at hv; simpa using e.injective (hT.inj hv))
  px := disjoint_left.2 (by
    rintro _ ⟨u, rfl⟩ (⟨v, hv⟩ | ⟨v, hv⟩) <;>
    · rw [h.left] at hv; simpa using e.injective (hT.inj hv))
  qx := disjoint_left.2 (by
    rintro _ ⟨u, rfl⟩ (⟨v, hv⟩ | ⟨v, hv⟩) <;>
    · rw [h.right] at hv; simpa using e.injective (hT.inj hv))

theorem BrDec.vol {e} (h : BrDec T A B e) :
    diskVolume T.filling.2 = diskVolume A.filling.2 + diskVolume B.filling.2 + 0 :=
  (P487.bridge_weight _ _ _ h.per e h.join).1

theorem FcDec.vol {s runs e} (hT : Good T) (h : FcDec T A B s runs e) :
    diskVolume T.filling.2 = diskVolume A.filling.2 + diskVolume B.filling.2 + (runWord s runs).length := by
  have h1 : ((runWord s runs).filter id).length = runs.length := by rw [← ct_total, run_true]
  exact (P487.face_weight A.filling.2 B.filling.2 (runWord s runs) T.filling (by rw [h1]; exact h.per.symm)
    (by rw [h1, P480.runWord_length, h.inner]) (h.rw hT).pos e h.join).1

/-- The edge behind the root is a slot exactly at a bridge. -/
theorem BrDec.flip_slot {e} (h : BrDec T A B e) :
    boundaryDart T.filling.2 (A.filling.1+1) = some (e (.inr true)) := by
  rw [h.join.2.2.2 _ (by have := h.per; omega), iter_mid]

theorem FcDec.flip_slot {s runs e} (hT : Good T) (h : FcDec T A B s runs e) :
    ¬ Slot T.filling.2 (e (.inl (.inr true))) := by
  intro hs
  rcases face_slots (h.rw hT) h.join h.per' hs with h1 | ⟨a, n, h1, -⟩ <;> cases h1
end one

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop}
  {T A B : ED x} {T' A' B' : ED x'}

theorem parts_out {X : Set (Sd x)} (hp : Parts T A B X) (hD : rg D ⊆ rg A ∨ rg D ⊆ rg B) {a} (ha : a ∈ X) :
    a ∉ rg D := by
  rintro hh
  rcases hD with h1 | h1
  · exact disjoint_left.1 hp.px (h1 hh) ha
  · exact disjoint_left.1 hp.qx (h1 hh) ha

theorem parts_lift' (h : Outside x x' D D' ρ) {X X'}
    (hT : Big D D' ρ T T') (hp : Parts T A B X) (hp' : Parts T' A' B' X')
    (h1 : ∀ a ∈ X, ∃ a' ∈ X', ρ a a') (h2 : ∀ a' ∈ X', ∃ a ∈ X, ρ a a')
    (perP : A'.filling.1 = A.filling.1) (perQ : B'.filling.1 = B.filling.1)
    (bP : A'.blue = A.blue) (bQ : B'.blue = B.blue)
    (sP : ∀ i < A.filling.1, ∀ b b', boundaryDart A.filling.2 i = some b →
      boundaryDart A'.filling.2 i = some b' → ρ (A.dart b) (A'.dart b'))
    (sQ : ∀ i < B.filling.1, ∀ b b', boundaryDart B.filling.2 i = some b →
      boundaryDart B'.filling.2 i = some b' → ρ (B.dart b) (B'.dart b'))
    {N : ℕ} (v : diskVolume T.filling.2 = diskVolume A.filling.2 + diskVolume B.filling.2 + N)
    (v' : diskVolume T'.filling.2 = diskVolume A'.filling.2 + diskVolume B'.filling.2 + N)
    (hD : rg D ⊆ rg A ∨ rg D ⊆ rg B) : DiskLift D D' ρ A A' ∧ DiskLift D D' ρ B B' := by
  have all : ∀ {C : ED x} {C' : ED x'}, C'.filling.1 = C.filling.1 →
      (∀ i < C.filling.1, ∀ b b', boundaryDart C.filling.2 i = some b →
        boundaryDart C'.filling.2 i = some b' → ρ (C.dart b) (C'.dart b')) →
      ∀ i b b', boundaryDart C.filling.2 i = some b →
        boundaryDart C'.filling.2 i = some b' → ρ (C.dart b) (C'.dart b') := by
    intro C C' hp hs i b b' h1 h2
    refine hs (i % C.filling.1) (Nat.mod_lt _ (pos_of_dart b)) b b' (by rw [P160.boundary_mod, h1]) ?_
    rw [← hp, P160.boundary_mod, h2]
  rcases hD with hD | hD
  · exact parts_lift (N := N) h hT hp hp' h1 h2 perP perQ bP bQ (all perP sP) (all perQ sQ) v v' hD
  · exact (parts_lift (N := N) h hT hp.swap hp'.swap h1 h2 perQ perP bQ bP (all perQ sQ) (all perP sP)
      (by omega) (by omega) hD).symm

theorem slot_zero {y : PalmSample} {T : ED y} (hT : Good T) {α : Type} {f g : α → α} {c : α → Prop} {root : α}
    {e : α ≃ DiskDart T.filling.2} (h : IsJoin T.filling f g c root e) :
    boundaryDart T.filling.2 0 = some (e root) := h.2.2.2 0 (by have := hT.two; omega)

theorem br_br (h : Outside x x' D D' ρ) (gT : Good T) (gT' : Good T') (hT : Big D D' ρ T T') {e e'}
    (hb : BrDec T A B e) (hb' : BrDec T' A' B' e') (hD : rg D ⊆ rg A ∨ rg D ⊆ rg B) :
    DiskLift D D' ρ A A' ∧ DiskLift D D' ρ B B' := by
  have hp := hb.parts gT
  have h0 : ρ (T.dart (e (.inr false))) (T'.dart (e' (.inr false))) :=
    hT.slots 0 _ _ (slot_zero gT hb.join) (slot_zero gT' hb'.join)
  have h1 : ρ (T.dart (e (.inr true))) (T'.dart (e' (.inr true))) := by
    have := rel_flip h gT.loc gT'.loc h0 (parts_out hp hD ⟨_, rfl⟩)
    rwa [← hb.join.1, ← hb'.join.1] at this
  have p := hb.per
  have p' := hb'.per
  have pT := hT.per
  have hper : A'.filling.1 = A.filling.1 := by
    have h2 := (slot_iff hT.slots h gT.inj gT'.inj hT.per h1 (A.filling.1+1)).1 hb.flip_slot
    have := bd_inj _ (by omega) (by omega) (h2.trans hb'.flip_slot.symm)
    omega
  refine parts_lift' h hT hp (hb'.parts gT') ?_ ?_ hper (by omega)
    (by rw [hb.blueA, hb'.blueA, hT.blue]) (by rw [hb.blueB, hb'.blueB, hT.blue]) ?_ ?_ hb.vol hb'.vol hD
  · rintro _ ⟨_ | _, rfl⟩
    · exact ⟨_, ⟨_, rfl⟩, h0⟩
    · exact ⟨_, ⟨_, rfl⟩, h1⟩
  · rintro _ ⟨_ | _, rfl⟩
    · exact ⟨_, ⟨_, rfl⟩, h0⟩
    · exact ⟨_, ⟨_, rfl⟩, h1⟩
  · intro i hi b b' c c'
    rw [hb.left, hb'.left]
    refine hT.slots (i+1) _ _ ?_ ?_
    · rw [hb.join.2.2.2 _ (by omega), iter_left hi c]
    · rw [hb'.join.2.2.2 _ (by omega), iter_left (by omega) c']
  · intro i hi b b' c c'
    rw [hb.right, hb'.right]
    refine hT.slots (A.filling.1+2+i) _ _ ?_ ?_
    · rw [hb.join.2.2.2 _ (by omega), iter_right hi c]
    · rw [← hper, hb'.join.2.2.2 _ (by omega), iter_right (by omega) c']

theorem br_fc (h : Outside x x' D D' ρ) (gT : Good T) (gT' : Good T') (hT : Big D D' ρ T T') {e s runs e'}
    (hb : BrDec T A B e) (hb' : FcDec T' A' B' s runs e') (hD : rg D ⊆ rg A ∨ rg D ⊆ rg B) : False := by
  have h0 := hT.slots 0 _ _ (slot_zero gT hb.join) (slot_zero gT' hb'.join)
  have h1 := rel_flip h gT.loc gT'.loc h0 (parts_out (hb.parts gT) hD ⟨_, rfl⟩)
  rw [← hb.join.1, ← hb'.join.1] at h1
  exact hb'.flip_slot gT' ⟨_, (slot_iff hT.slots h gT.inj gT'.inj hT.per h1 _).1 hb.flip_slot⟩

theorem fc_br (h : Outside x x' D D' ρ) (gT : Good T) (gT' : Good T') (hT : Big D D' ρ T T') {s runs e e'}
    (hb : FcDec T A B s runs e) (hb' : BrDec T' A' B' e') (hD : rg D ⊆ rg A ∨ rg D ⊆ rg B) : False := by
  have h0 := hT.slots 0 _ _ (slot_zero gT hb.join) (slot_zero gT' hb'.join)
  have h1 := rel_flip h gT.loc gT'.loc h0 (parts_out (hb.parts gT) hD (.inl ⟨_, rfl⟩))
  rw [← hb.join.1, ← hb'.join.1] at h1
  exact hb.flip_slot gT ⟨_, (slot_iff hT.slots h gT.inj gT'.inj hT.per h1 _).2 hb'.flip_slot⟩

end CriticalFK.P1615
