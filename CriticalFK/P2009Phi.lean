import CriticalFK.P1490Map
import CriticalFK.P2009Run

/-! P2009: the map `P1490.phi` between the two cells of one disk carries the parts of the disk in one sphere to the same parts in
the other one: cells, slots, exposed pieces, frontiers. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2009
open ST1 I01 S03 P490 P506 P1490

variable {m n : ℕ+} {M : Decorated m} {N : Decorated n} {F : S08.Filling}
variable {u : DiskDart F.2 → TutteSide M} {v : DiskDart F.2 → TutteSide N} {s : ST1.Flag m} {s' : ST1.Flag n} {b : Bool}

theorem phi_origin (h : Pair F u v s s' b) (a : DiskDart F.2) : phi F u v s' (sideOrigin M (u a)) = sideOrigin N (v a) := by
  cases hu : u a with
  | inl t =>
    obtain ⟨t', h1, h2⟩ := h.twin hu
    rw [h1, origin_inl, origin_inl, h.phi_eq h2 (.inl ⟨a, hu⟩), (h.kind h2).1]
  | inr q =>
    obtain ⟨q', hv⟩ : ∃ q', v a = .inr q' := by
      cases hv : v a with
      | inr q' => exact ⟨q', rfl⟩
      | inl t' =>
        obtain ⟨w, hw, -⟩ := h.symm.twin hv
        rw [hu] at hw; cases hw
    have hn : Near u v (triangleFlag M q) (triangleFlag N q') := ⟨a, q, q', hu, hv, .inl ⟨rfl, rfl⟩⟩
    rw [hv, origin_inr, origin_inr, h.phi_eq hn.seam, (h.kind hn).1]
    right
    rw [base_seam, bary_corner, ite_eq_right]
    have h1 := (first_iff M _).1 (P70.triangleFlag_first M q)
    unfold baseAt
    revert h1
    generalize (triangleFlag M q).2 = b
    by_cases ho : (triangleFlag M q).1.1 ∈ M.2 <;> cases b <;> simp [cr, ho]

section Part
variable {T : EmbeddedDisk M} {T' : EmbeddedDisk N}

theorem Rel.flags (h : Pair F u v s s' b) (hr : Rel u v false T T') (hT : DiskGeometry T) (hT' : DiskGeometry T') {t t'}
    (ht : Near u v t t') : t ∈ T.flags ↔ t' ∈ T'.flags := by
  rw [(P1487.good hT).flags_iff, (P1487.good hT').flags_iff]
  obtain ⟨⟨P, h1, h2, -⟩, -⟩ := hr
  rw [h1, h2]
  constructor
  · rintro ⟨a, ha⟩; exact ⟨a, h.dart ha ht⟩
  · rintro ⟨a, ha⟩; exact ⟨a, h.symm.dart ha ht.symm⟩

theorem Rel.flag_in (h : Pair F u v s s' b) (hr : Rel u v false T T') (hT : DiskGeometry T) {t} (ht : t ∈ T.flags) :
    ∃ a t', u a = .inl t ∧ v a = .inl t' ∧ Near u v t t' := by
  rw [(P1487.good hT).flags_iff] at ht
  obtain ⟨⟨P, h1, -, -⟩, -⟩ := hr
  rw [h1] at ht
  obtain ⟨a, ha⟩ := ht
  obtain ⟨t', h2, h3⟩ := h.twin ha
  exact ⟨_, t', ha, h2, h3⟩

theorem Rel.symm (hr : Rel u v false T T') : Rel v u false T' T := by
  obtain ⟨⟨P, h1, h2, h3⟩, h4⟩ := hr
  refine ⟨⟨P, h2, h1, fun hz => ?_⟩, ?_⟩
  · obtain ⟨a, e1, e2⟩ := h3 hz; exact ⟨a, e2, e1⟩
  · rw [h4]; cases T.blue <;> rfl

theorem range_image (h : Pair F u v s s' b) {a t t'} (ha : u a = .inl t) (ht : Near u v t t') :
    phi F u v s' '' range (flagInclusion M.1.val t) = range (flagInclusion N.1.val t') := by
  rw [← image_univ, h.image_part ht fun p _ => .inl ⟨a, ha⟩, image_univ]

/-- Images of unions of flags. -/
theorem flags_image (h : Pair F u v s s' b) {A : Set (ST1.Flag m)} {A' : Set (ST1.Flag n)}
    (hA : ∀ t ∈ A, ∃ a t', u a = .inl t ∧ Near u v t t' ∧ t' ∈ A') (hA' : ∀ t' ∈ A', ∃ a t, v a = .inl t' ∧ Near u v t t' ∧ t ∈ A) :
    phi F u v s' '' (⋃ t ∈ A, range (flagInclusion M.1.val t)) = ⋃ t ∈ A', range (flagInclusion N.1.val t) := by
  rw [image_iUnion₂]
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨t, ht, hz⟩
    obtain ⟨a, t', h1, h2, h3⟩ := hA t ht
    rw [range_image h h1 h2] at hz
    exact ⟨t', h3, hz⟩
  · rintro ⟨t', ht', hz⟩
    obtain ⟨a, t, h1, h2, h3⟩ := hA' t' ht'
    refine ⟨t, h3, ?_⟩
    rw [range_image h (h.symm.dart h1 h2.symm) h2]; exact hz

theorem Rel.size (hr : Rel u v false T T') : T.filling.1 = T'.filling.1 := by
  obtain ⟨⟨P, h1, h2, -⟩, -⟩ := hr
  rw [h1, h2]

theorem Rel.slot (h : Pair F u v s s' b) (hr : Rel u v false T T') (i : ℕ) :
    phi F u v s' '' T.slotTrace i = T'.slotTrace i := by
  rcases Nat.eq_zero_or_pos T.filling.1 with h0 | h0
  · rw [P1487.point_tip h0, P1487.point_tip (hr.size.symm.trans h0), image_singleton]
    obtain ⟨⟨P, h1, h2, h3⟩, -⟩ := hr
    obtain ⟨a, e1, e2⟩ := h3 (by rw [h1] at h0; exact h0)
    rw [e1, e2, phi_origin h]
  · obtain ⟨⟨P, h1, h2, -⟩, -⟩ := hr
    rw [h1] at h0 ⊢
    rw [h2]
    obtain ⟨a, ha⟩ := bd_exists P.filling.2 h0 i
    rw [P1487.slotTrace_some (E := ⟨P.filling, fun a => u (P.dart a), _, _⟩) ha,
      P1487.slotTrace_some (E := ⟨P.filling, fun a => v (P.dart a), _, _⟩) ha, h.image_side]

theorem Rel.cell (h : Pair F u v s s' b) (hr : Rel u v false T T') (hT : DiskGeometry T) (hT' : DiskGeometry T') :
    phi F u v s' '' T.cell = T'.cell := by
  have e1 := flags_image h (A := T.flags) (A' := T'.flags) (fun t ht => by
      obtain ⟨a, t', h1, -, h3⟩ := hr.flag_in h hT ht
      exact ⟨a, t', h1, h3, (hr.flags h hT hT' h3).1 ht⟩) (fun t' ht' => by
      obtain ⟨a, t, h1, -, h3⟩ := hr.symm.flag_in h.symm hT' ht'
      exact ⟨a, t, h1, h3.symm, (hr.flags h hT hT' h3.symm).2 ht'⟩)
  unfold EmbeddedDisk.cell
  rw [image_union, image_union, e1]
  have e2 : phi F u v s' '' T.edgeSkeleton = T'.edgeSkeleton := by
    obtain ⟨⟨P, h1, h2, -⟩, -⟩ := hr
    rw [h1, h2]
    unfold EmbeddedDisk.edgeSkeleton
    rw [image_iUnion]
    exact iUnion_congr fun a => h.image_side _
  rw [e2]
  congr 1
  rcases Nat.eq_zero_or_pos T.filling.1 with h0 | h0
  · have hs := hr.slot h 0
    rw [P1487.point_tip h0, P1487.point_tip (hr.size.symm.trans h0)] at hs
    have a1 : {q | T.filling.1 = 0 ∧ q = flagInclusion M.1.val T.anchor (triangleCorner (if T.blue then 0 else 2))} = {T.point} := by
      ext q; exact ⟨fun h => h.2, fun h => ⟨h0, h⟩⟩
    have a2 : {q | T'.filling.1 = 0 ∧ q = flagInclusion N.1.val T'.anchor (triangleCorner (if T'.blue then 0 else 2))} = {T'.point} := by
      ext q; exact ⟨fun h => h.2, fun h => ⟨hr.size.symm.trans h0, h⟩⟩
    rw [a1, a2]; exact hs
  · have h0' := hr.size ▸ h0
    ext q; constructor
    · rintro ⟨_, ⟨h1, -⟩, -⟩; omega
    · rintro ⟨h1, -⟩; omega

end Part

variable {G : DrawnTrace M} {G' : DrawnTrace N} {l : List (F14.Step × S08.Filling)}

/-- Two drawings of one exploration. -/
structure Both (F : S08.Filling) (u : DiskDart F.2 → TutteSide M) (v : DiskDart F.2 → TutteSide N) (G : DrawnTrace M) (G' : DrawnTrace N) : Prop where
  trace : G.trace = G'.trace
  geo : ∀ k, DiskGeometry (G.state k) ∧ DiskGeometry (G'.state k)
  geoC : ∀ k, DiskGeometry (G.child k) ∧ DiskGeometry (G'.child k)
  state : ∀ k, Rel u v false (G.state k) (G'.state k)
  child : ∀ k, Rel u v false (G.child k) (G'.child k)
  last : Rel u v false G.last G'.last ∧ DiskGeometry G.last ∧ DiskGeometry G'.last

variable (h : Pair F u v s s' b) (H : Both F u v G G')
include h H

theorem Both.exposed (k : ℕ) : phi F u v s' '' G.exposed k = G'.exposed k := by
  unfold DrawnTrace.exposed
  rw [image_union, image_union, (H.state k).slot h, (H.state (k+1)).slot h]
  congr 2
  have g1 := H.geo k
  have g2 := H.geo (k+1)
  have g3 := H.geoC k
  refine flags_image h (fun t ht => ?_) fun t' ht' => ?_
  · obtain ⟨a, t', h1, -, h3⟩ := (H.state k).flag_in h g1.1 ht.1
    exact ⟨a, t', h1, h3, ((H.state k).flags h g1.1 g1.2 h3).1 ht.1, fun hh => ht.2 (hh.imp
      ((H.child k).flags h g3.1 g3.2 h3).2 ((H.state (k+1)).flags h g2.1 g2.2 h3).2)⟩
  · obtain ⟨a, t, h1, -, h3⟩ := (H.state k).symm.flag_in h.symm g1.2 ht'.1
    exact ⟨a, t, h1, h3.symm, ((H.state k).flags h g1.1 g1.2 h3.symm).2 ht'.1, fun hh => ht'.2 (hh.imp
      ((H.child k).flags h g3.1 g3.2 h3.symm).1 ((H.state (k+1)).flags h g2.1 g2.2 h3.symm).1)⟩

theorem Both.trunk (U : Set ℕ) : phi F u v s' '' G.trunk U = G'.trunk U := by
  unfold DrawnTrace.trunk
  rw [image_iUnion₂]
  exact iUnion₂_congr fun k _ => H.exposed h k

theorem Both.born (U : Set ℕ) : phi F u v s' '' G.born U = G'.born U := by
  unfold DrawnTrace.born
  rw [image_iUnion₂]
  exact iUnion₂_congr fun k _ => (H.child k).cell h (H.geoC k).1 (H.geoC k).2

theorem Both.frontier (k : ℕ) (S : Set ℤ) : phi F u v s' '' G.frontier k S = G'.frontier k S := by
  unfold DrawnTrace.frontier
  rw [image_iUnion₂, H.trace, (H.state k).size]
  exact iUnion₂_congr fun i _ => (H.state k).slot h i

omit h H in
theorem Rel.arc {T : EmbeddedDisk M} {T' : EmbeddedDisk N} (h : Pair F u v s s' b) (hr : Rel u v false T T') (o : ℕ) (S : Set ℕ) :
    phi F u v s' '' T.arc o S = T'.arc o S := by
  unfold EmbeddedDisk.arc
  dsimp only
  rw [image_iUnion₂, hr.size]
  exact iUnion₂_congr fun i _ => hr.slot h i

end CriticalFK.P2009
#print axioms CriticalFK.P2009.Both.trunk
#print axioms CriticalFK.P2009.Rel.cell
