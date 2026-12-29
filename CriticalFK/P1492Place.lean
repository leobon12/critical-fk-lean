import CriticalFK.P1492Curve
import CriticalFK.P1492Fitted

/-! P1492: from flags to sets: slots, their halves, tips and the exposed pieces of the second walk have their place. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1492
open I01 S03 ST1 P490 P506 P579 P1487

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}

section Fits
variable {D : EmbeddedDisk M} {D' : EmbeddedDisk M'} {near far : Set (FlagSphere M.1.val)}
  {rel : Flag n → Flag n' → Prop} {gap out : Flag n' → Prop} (F : Fit D D' near far rel gap out)

theorem base_points {t : Flag n} {x} (hx : x ∈ tutteSideTrace M (bs M t)) :
    ∃ u p, bs M u = bs M t ∧ barycentric p (bi M u) = 0 ∧ x = flagInclusion M.1.val u p := by
  rw [base_sides] at hx
  rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · exact ⟨t, p, rfl, hp, rfl⟩
  · refine ⟨seam M t, p, congrArg Sum.inr (P70.triangleOf_seam M t), ?_, rfl⟩
    rw [bi_seam]; exact hp

theorem trace_sides (s : TutteSide M) (h : ∃ t, bs M t = s) (b : Bool) : H19.halfSide M b s ⊆ tutteSideTrace M s ∧ sideOrigin M s ∈ tutteSideTrace M s := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨?_, sideOrigin_mem_trace M _⟩
  have e : bs M (triangleFlag M (triangleOf M t)) = bs M t := congrArg Sum.inr (P70.triangleOf_triangleFlag M _)
  rintro _ ⟨p, hp, rfl⟩
  rw [← e, base_sides]
  cases b
  · exact .inr ⟨p, hp, rfl⟩
  · exact .inl ⟨p, hp, rfl⟩

include F

/-- The trace of a side of one class lies in the set of this class. -/
theorem Fit.cls_sub {A : Set (FlagSphere M.1.val)} {G : Flag n' → Prop} (hG : ∀ {u'}, G u' → G (S03.seam M' u')) (hr : ∀ {u u'}, rel u u' → ¬ G u')
    {s' : TutteSide M'} (h : Cls A rel G s') (hc : tutteSideTrace M' s' ⊆ D'.cell) : tutteSideTrace M' s' ⊆ SideSet D D' A rel G := by
  obtain ⟨t', rfl⟩ : ∃ t', bs M' t' = s' := by
    rcases h with ⟨t', h, -⟩ | ⟨s, ⟨-, t', -, -, h⟩, -⟩ <;> exact ⟨t', h⟩
  intro x hx
  refine ⟨hc hx, ?_⟩
  obtain ⟨u', p, hb, hp, rfl⟩ := base_points hx
  refine ⟨u', p, rfl, ?_⟩
  rw [← hb] at h
  rcases F.cls (G := G) hG hr h with ⟨h1, -⟩ | ⟨u, h1, h2⟩
  · exact .inl h1
  · refine .inr ⟨u, h1, subset_starHull D A (h2 (on_base ?_))⟩
    rw [bi_sim (F.sim h1)]; exact hp

omit F in
theorem flag_sub {A : Set (FlagSphere M.1.val)} {G : Flag n' → Prop} {t' : Flag n'} (h : G t') (hc : t' ∈ D'.flags) :
    range (flagInclusion M'.1.val t') ⊆ SideSet D D' A rel G := by
  rintro _ ⟨p, rfl⟩
  exact ⟨flag_cell hc ⟨p, rfl⟩, t', p, rfl, .inl h⟩

/-- Related triangles have related first flags. -/
theorem Fit.first_flags {s : TutteSide M} {s' : TutteSide M'} (h : TR rel s s') : ∃ q q', s = .inr q ∧ s' = .inr q' ∧
    rel (triangleFlag M q) (triangleFlag M' q') ∧ rel (S03.seam M (triangleFlag M q)) (S03.seam M' (triangleFlag M' q')) := by
  obtain ⟨t, t', h1, rfl, rfl⟩ := h
  refine ⟨_, _, rfl, rfl, ?_⟩
  have key : rel (triangleFlag M (triangleOf M t)) (triangleFlag M' (triangleOf M' t')) := by
    have hs := F.sim h1
    have e : P70.firstFlag M t ↔ P70.firstFlag M' t' := by
      have h2 := hs.1
      have h3 := hs.2
      unfold P84.Occ at h3
      unfold P70.firstFlag
      rw [h2]; simp only [h3]
    by_cases hf : P70.firstFlag M t
    · rw [P70.triangleFlag_of_first M t hf, P70.triangleFlag_of_first M' t' (e.1 hf)]; exact h1
    · rw [P70.triangleFlag_of_second M t hf, P70.triangleFlag_of_second M' t' fun h => hf (e.2 h)]; exact F.seam h1
  exact ⟨key, F.seam key⟩

theorem Fit.origin {s : TutteSide M} {s' : TutteSide M'} (h : TR rel s s') : Pair (M := M) (M' := M') rel (sideOrigin M s) (sideOrigin M' s') := by
  obtain ⟨q, q', rfl, rfl, h1, h2⟩ := F.first_flags h
  refine ⟨_, _, triangleCorner (if (triangleFlag M q).2 then 2 else 0), h2, rfl, ?_⟩
  rw [(F.sim h1).1]; rfl

/-- The halves of related slots: point by point on related flags. -/
theorem Fit.halves {s : TutteSide M} {s' : TutteSide M'} (h : TR rel s s') (b : Bool) : ∃ u u' i, rel u u' ∧
    H19.halfSide M b s = flagInclusion M.1.val u '' {p | barycentric p i = 0} ∧ H19.halfSide M' b s' = flagInclusion M'.1.val u' '' {p | barycentric p i = 0} := by
  obtain ⟨q, q', rfl, rfl, h1, h2⟩ := F.first_flags h
  have e : bi M (triangleFlag M q) = bi M' (triangleFlag M' q') := bi_sim (F.sim h1)
  cases b
  · refine ⟨_, _, bi M (triangleFlag M q), h2, rfl, ?_⟩
    rw [e]; rfl
  · refine ⟨_, _, bi M (triangleFlag M q), h1, rfl, ?_⟩
    rw [e]; rfl

end Fits

/-- The trace of a rim side is quiet if it avoids the set. -/
theorem side_quiet {red : Bool} {D : EmbeddedDisk M} {A : Set (FlagSphere M.1.val)} (hD : DiskGeometry D) (hb : D.blue = !red) {k : ℕ} {s} (hs : sd D k = some s)
    (hd : Disjoint (tutteSideTrace M s) A) : tutteSideTrace M s ⊆ quiet red D A := by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hs
  cases red
  · obtain ⟨q, hq, hc⟩ := hD.colour k a ha
    rw [hb] at hc
    obtain ⟨d, hd'⟩ := occ_trace (M := M) (q := q) (by
      by_contra ho
      have h1 := P84.base_color M (triangleFlag M q)
      rw [P70.triangleOf_triangleFlag] at h1
      change (!(triangleFlag M q).2) = _ at h1
      rw [hc] at h1
      simp [ho] at h1)
    rw [← hq] at hd'
    rw [hd'] at hd ⊢
    exact fun x hx => .inl (.inr (mem_iUnion₂.2 ⟨d, ⟨hd'.symm.subset.trans (trace_cell D a), hd⟩, hx⟩))
  · exact fun x hx => .inr (mem_iUnion₂.2 ⟨a, hd, hx⟩)

/-! ### The place of a set -/

/-- `H19.SamePlace`, written for two disks. -/
def Spot (red : Bool) (D : EmbeddedDisk M) (D' : EmbeddedDisk M') (near far : Set (FlagSphere M.1.val)) (rel : Flag n → Flag n' → Prop) (gap out : Flag n' → Prop)
    (S : Set (FlagSphere M.1.val)) (S' : Set (FlagSphere M'.1.val)) : Prop :=
  (S ⊆ quiet red D (near ∪ far) ∧ S' = phi M' rel '' S) ∨ (S ⊆ (starHull D)^[2] near ∧ S' ⊆ NSet D D' near rel gap) ∨
    (S ⊆ (starHull D)^[2] far ∧ S' ⊆ FSet D D' far rel out)

section Spots
variable {red : Bool} {D : EmbeddedDisk M} {D' : EmbeddedDisk M'} {near far : Set (FlagSphere M.1.val)}
  {rel : Flag n → Flag n' → Prop} {gap out : Flag n' → Prop} (F : Fit D D' near far rel gap out)

theorem in_two (A : Set (FlagSphere M.1.val)) : A ⊆ (starHull D)^[2] A := (subset_starHull D A).trans star_two

variable (hD : DiskGeometry D) (hb : D.blue = !red) (h0 : 0 < D.filling.1)
include F hD hb h0

theorem Fit.spot_point {s : TutteSide M} {s' : TutteSide M'} (h : V near far rel gap out s s') (hc : tutteSideTrace M s ⊆ D.cell) (hc' : tutteSideTrace M' s' ⊆ D'.cell) :
    Spot red D D' near far rel gap out {sideOrigin M s} {sideOrigin M' s'} := by
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases F.toMatch.pair_cases hD hb h0 (hc (sideOrigin_mem_trace M s)) (F.origin h) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨singleton_subset_iff.2 h1, by rw [image_singleton, h2]⟩
    · exact .inr (.inl ⟨singleton_subset_iff.2 (star_two h1), singleton_subset_iff.2 h2⟩)
    · exact .inr (.inr ⟨singleton_subset_iff.2 (star_two h1), singleton_subset_iff.2 h2⟩)
  · exact .inr (.inl ⟨singleton_subset_iff.2 (in_two _ (h1 (sideOrigin_mem_trace M s))),
      singleton_subset_iff.2 (F.cls_sub (G := gap) F.gapS F.relGap h2 hc' (sideOrigin_mem_trace M' s'))⟩)
  · exact .inr (.inr ⟨singleton_subset_iff.2 (in_two _ (h1 (sideOrigin_mem_trace M s))),
      singleton_subset_iff.2 (F.cls_sub (G := out) F.outS F.relOut h2 hc' (sideOrigin_mem_trace M' s'))⟩)

omit h0 in
theorem Fit.spot_half {s : TutteSide M} {s' : TutteSide M'} {k : ℕ} (hs : sd D k = some s) (h : TR rel s s') (hc' : tutteSideTrace M' s' ⊆ D'.cell) (b : Bool) :
    Spot red D D' near far rel gap out (H19.halfSide M b s) (H19.halfSide M' b s') := by
  obtain ⟨t, t', -, e, e'⟩ := id h
  obtain ⟨a, -, ha⟩ := Option.map_eq_some_iff.1 hs
  have hsub := (trace_sides s ⟨t, e⟩ b).1
  have hsub' := (trace_sides s' ⟨t', e'⟩ b).1
  obtain ⟨u, u', i, hu, e1, e2⟩ := F.halves h b
  have star : ∀ (A : Set (FlagSphere M.1.val)) (G : Flag n' → Prop), (tutteSideTrace M s ∩ A).Nonempty →
      H19.halfSide M b s ⊆ (starHull D)^[2] A ∧ H19.halfSide M' b s' ⊆ SideSet D D' A rel G := by
    intro A G hA
    have h1 : tutteSideTrace M s ⊆ starHull D A := by rw [← ha] at hA ⊢; exact star_side hA
    refine ⟨(hsub.trans h1).trans star_two, fun x hx => ⟨hc' (hsub' hx), ?_⟩⟩
    rw [e2] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨u', p, rfl, .inr ⟨u, hu, h1 (hsub (by rw [e1]; exact ⟨p, hp, rfl⟩))⟩⟩
  by_cases h1 : (tutteSideTrace M s ∩ near).Nonempty
  · exact .inr (.inl (star near gap h1))
  by_cases h2 : (tutteSideTrace M s ∩ far).Nonempty
  · exact .inr (.inr (star far out h2))
  have hq := side_quiet (A := near ∪ far) hD hb hs (disjoint_union_right.2 ⟨disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h1),
    disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h2)⟩)
  refine .inl ⟨hsub.trans hq, ?_⟩
  have hv : ∀ p, barycentric p i = 0 → phi M' rel (flagInclusion M.1.val u p) = flagInclusion M'.1.val u' p := fun p hp => by
    obtain ⟨q1, q2, q3⟩ := quiet_off (hq (hsub (by rw [e1]; exact ⟨p, hp, rfl⟩)))
    exact F.toMatch.phi_eq q1 q2 q3 ⟨u, u', p, hu, rfl, rfl⟩
  rw [e1, e2, image_image]
  exact (image_congr fun p hp => hv p hp).symm

end Spots

end CriticalFK.P1492
