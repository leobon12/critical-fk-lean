import CriticalFK.P1335Final
import CriticalFK.P1311Slices
import CriticalFK.P1374Touch
import CriticalFK.P952Ring
import CriticalFK.P191Disjoint
import CriticalFK.P873Node

/-! P1587: a positive disk which is not one of the two root disks is the inner side of a complete interface loop. The loop
does not meet the cell, and every flag outside which touches the cell touches it at a flag of the loop. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1587
open I01 S03 S08 S48 ST1 P490 P84 P872

variable {n : ℕ+} {M : Decorated n}

/-- The triangles next to the disk are those of one loop. -/
structure Ringed (D : EmbeddedDisk M) (L : Interface M.1.val M.2) : Prop where
  loc : P659.Located D
  pos : 0 < D.filling.1
  off : ∀ a t, D.dart a = .inl t → comp M t ≠ L
  near : ∀ a, Slot D.filling.2 a → ∃ t, tutteNext M (D.dart a) = .inl t ∧ comp M t = L

variable {D : EmbeddedDisk M} {L : Interface M.1.val M.2}

def InD (D : EmbeddedDisk M) (u : Flag n) : Prop := ∃ a, D.dart a = .inl u

theorem comp_seam (u : Flag n) : comp M (seam M u) = comp M u := P70.seam_component M u

theorem Ringed.next_in (H : Ringed D L) {a t} (h : tutteNext M (D.dart a) = .inl t) : InD D t ∨ comp M t = L := by
  by_cases hs : Slot D.filling.2 a
  · obtain ⟨u, h1, h2⟩ := H.near a hs
    cases Sum.inl.inj (h.symm.trans h1); exact .inr h2
  · exact .inl ⟨_, (H.loc.next a hs).trans h⟩

theorem Ringed.crossed (H : Ringed D L) {a t} (h : D.dart a = .inl t) : ¬ Slot D.filling.2 a :=
  fun hs => hs.uncrossed ((H.loc.cross a).2 ⟨t, h⟩)

theorem Ringed.base (H : Ringed D L) {u} (h : InD D u) : ∃ c, D.dart c = .inr (triangleOf M u) := by
  obtain ⟨a, ha⟩ := h
  have h1 := H.loc.next a (H.crossed ha)
  rw [ha] at h1
  rcases next_cases M u with ⟨h2, h3⟩ | ⟨h2, -⟩
  · rw [h2] at h1
    have h4 := H.loc.next _ (H.crossed h1)
    rw [h1, h3] at h4
    exact ⟨_, h4⟩
  · exact ⟨_, h1.trans h2⟩

theorem Ringed.seam_in (H : Ringed D L) {u} (h : InD D u) : InD D (seam M u) := by
  obtain ⟨a, ha⟩ := h
  have h1 := H.loc.next a (H.crossed ha)
  rw [ha] at h1
  rcases next_cases M u with ⟨h2, -⟩ | ⟨h2, h3⟩
  · exact ⟨_, h1.trans h2⟩
  · rw [h2] at h1
    refine (H.next_in (h1 ▸ h3)).resolve_right fun hc => H.off a u ha ?_
    rw [← comp_seam]; exact hc

theorem tri_in (H : Ringed D L) {u v} (h : triangleOf M u = triangleOf M v) (hu : InD D u ∨ comp M u = L) :
    InD D v ∨ comp M v = L := by
  rcases (P70.triangleOf_eq_iff M u v).1 h with rfl | rfl
  · exact hu
  · exact hu.imp H.seam_in fun h => (comp_seam u).trans h

theorem Ringed.step (H : Ringed D L) {u} (h : InD D u) (i : Fin 3) :
    InD D (across M.1.val i u) ∨ comp M (across M.1.val i u) = L := by
  rcases side_cases M u i with rfl | ⟨he, -⟩ | ⟨he, -, -⟩
  · obtain ⟨a, ha⟩ := h
    exact .inl ⟨_, (H.loc.flip a).trans (by rw [ha]; rfl)⟩
  · rw [he]; exact .inl (H.seam_in h)
  · rw [he]
    obtain ⟨c, hc⟩ := H.base h
    have h1 := H.loc.flip c
    rw [hc, P70.tutteFlip_triangleOf] at h1
    have h2 : tutteNext M (D.dart (diskFlip D.filling.2 c)) =
        .inl (triangleFlag M (triangleOf M (P70.otherSeam M u))) := by rw [h1]; rfl
    exact tri_in H (P70.triangleOf_triangleFlag M _) (H.next_in h2)

theorem Ringed.flags_sub (H : Ringed D L) {u} (h : InD D u) : range (flagInclusion M.1.val u) ⊆ D.cell := by
  obtain ⟨a, ha⟩ := h
  exact mem_flags ha ((H.loc.cross a).2 ⟨u, ha⟩) rfl

/-- A point of the cell lies in a flag of the disk or in a flag of the loop. -/
theorem Ringed.cell_cases (H : Ringed D L) {y} (hy : y ∈ D.cell) :
    (∃ u, InD D u ∧ y ∈ range (flagInclusion M.1.val u)) ∨ ∃ u i, comp M u = L ∧ ((Occ M u ∧ i = 2) ∨ (¬ Occ M u ∧ i = 0)) ∧
      ∃ p, barycentric p i = 0 ∧ flagInclusion M.1.val u p = y := by
  rcases hy with (hy | hy) | ⟨h0, -⟩
  · obtain ⟨t, ⟨a, -, u, hu, ht⟩, hy⟩ := mem_iUnion₂.1 hy
    left
    rcases (P70.triangleOf_eq_iff M u t).1 ht with rfl | rfl
    · exact ⟨_, ⟨a, hu⟩, hy⟩
    · exact ⟨_, H.seam_in ⟨a, hu⟩, hy⟩
  · obtain ⟨a, hy⟩ := mem_iUnion.1 hy
    cases hd : D.dart a with
    | inl u =>
      rw [hd] at hy
      obtain ⟨p, -, rfl⟩ := hy
      exact .inl ⟨u, ⟨a, hd⟩, p, rfl⟩
    | inr q =>
      rw [hd] at hy
      have h1 : InD D (triangleFlag M q) ∨ comp M (triangleFlag M q) = L :=
        H.next_in (a := a) (by rw [hd]; rfl)
      have hside : ∀ u : Flag n, u.1.1 = (triangleFlag M q).1.1 → (Occ M u ∧ (if (triangleFlag M q).1.1 ∈ M.2 then (2 : Fin 3) else 0) = 2) ∨
          (¬ Occ M u ∧ (if (triangleFlag M q).1.1 ∈ M.2 then (2 : Fin 3) else 0) = 0) := by
        intro u hu
        by_cases h : (triangleFlag M q).1.1 ∈ M.2
        · exact .inl ⟨by unfold Occ; rw [hu]; exact h, by simp [h]⟩
        · exact .inr ⟨by unfold Occ; rw [hu]; exact h, by simp [h]⟩
      rcases hy with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · rcases h1 with h1 | h1
        · exact .inl ⟨_, h1, p, rfl⟩
        · exact .inr ⟨_, _, h1, hside _ rfl, p, hp, rfl⟩
      · rcases h1 with h1 | h1
        · exact .inl ⟨_, H.seam_in h1, p, rfl⟩
        · exact .inr ⟨_, _, (comp_seam _).trans h1, hside _ (P70.seam_edge M _), p, hp, rfl⟩
  · exact absurd h0 H.pos.ne'

/-- A loop without flags in the disk does not meet the cell. -/
theorem Ringed.disjoint_of (H : Ringed D L) {L' : Interface M.1.val M.2} (hoff : ∀ a t, D.dart a = .inl t → comp M t ≠ L') :
    Disjoint (interfaceTrace M.1.val M.2 L') D.cell := by
  refine disjoint_left.2 fun y hy hc => ?_
  obtain ⟨t, ht, s, rfl⟩ := hy
  have key : ∀ u p, flagInclusion M.1.val u p = flagInclusion M.1.val t (segmentPoint M.2 t s) →
      comp M u = L' ∧ P191.OnSegment M u p := by
    intro u p he
    have h1 := glue_lift M (Q := fun q => comp M q.1 = L' ∧ P191.OnSegment M q.1 q.2)
      (fun u p i hp hq => P191.segment_step M L' u p i hp hq) (Quotient.exact he)
    exact h1.mpr ⟨ht, P191.onSegment_point M t s⟩
  rcases H.cell_cases hc with ⟨u, ⟨a, ha⟩, p, hp⟩ | ⟨u, i, -, hi, p, h0, hp⟩
  · exact hoff a u ha (key u p hp).1
  · have h2 := (key u p hp).2
    unfold P191.OnSegment at h2
    rcases hi with ⟨ho, rfl⟩ | ⟨ho, rfl⟩
    · rw [ite_eq_left ho] at h2; rw [bary_two] at h0; linarith
    · rw [ite_eq_right ho] at h2; rw [bary_zero] at h0; linarith

/-- **The loop does not meet the cell.** -/
theorem Ringed.disjoint (H : Ringed D L) : Disjoint (interfaceTrace M.1.val M.2 L) D.cell := H.disjoint_of H.off

/-- **A flag outside which touches the cell touches it at a flag of the loop.** -/
theorem Ringed.touch (H : Ringed D L) {t y} (ht : ¬ range (flagInclusion M.1.val t) ⊆ D.cell)
    (hy : y ∈ range (flagInclusion M.1.val t)) (hc : y ∈ D.cell) :
    ∃ u, comp M u = L ∧ y ∈ range (flagInclusion M.1.val u) := by
  by_contra hno
  push Not at hno
  rcases H.cell_cases hc with ⟨u, hu, p, hp⟩ | ⟨u, i, hu, -, p, -, hp⟩
  · obtain ⟨p', hp'⟩ := hy
    have h1 := glue_lift M (Q := fun q => InD D q.1 ∧ flagInclusion M.1.val q.1 q.2 = y) (fun v q i hq hv => by
      have h2 : flagInclusion M.1.val (across M.1.val i v) q = y := (P84.inclusion_side M v i q hq).trans hv.2
      exact ⟨(H.step hv.1 i).resolve_right fun hc => hno _ hc ⟨q, h2⟩, h2⟩) (Quotient.exact (hp.trans hp'.symm))
    exact ht (H.flags_sub (h1.mp ⟨hu, hp⟩).1)
  · exact hno u hu ⟨p, hp⟩

/-- **An inner disk of an exposed face is ringed.** -/
theorem face_ringed {k : ℕ} {x : FiniteSample k} {z : PeelState (representative x.1.1)} (hz : P659.Located z.disk)
    (hv : z.Valid) {s : F14.Side} {runs : List ℕ} {C R : EmbeddedDisk (representative x.1.1)} (hC : P659.Located C)
    (hp : 0 < C.filling.1) (h : EmbeddedFace x z s runs C R) : ∃ L, Ringed C L := by
  obtain ⟨hk, hsum, hper, e, hm, hD, -, -, -, i, v, hi, -, -⟩ := h
  have H := run_RW C.filling.2 R.filling.2 s hk hsum.symm (by
    have hp := P656.valid_perimeter hv
    dsimp [SlotFrame.lengths, SideLengths.perimeter] at hp
    omega)
  have hring := P659.face_ring_keys hz hm
  have hcr : ∀ i b, diskCrossed z.disk.filling.2 (e (.inr (i, b))) := fun i b => (hm.2.2.1 _).1 trivial
  have hcross : ∀ i b, ∃ t, z.disk.dart (e (.inr (i, b))) = .inl t := fun i b => (hz.cross _).1 (hcr i b)
  have hnx : ∀ i b, tutteNext _ (z.disk.dart (e (.inr (i, b)))) =
      z.disk.dart (e (faceNext C.filling.2 R.filling.2 (runWord s runs) (.inr (i, b)))) := fun i b => by
    rw [hm.2.1, hz.next _ fun h => h.uncrossed (hcr i b)]
  have hcomp : ∀ i' b t, z.disk.dart (e (.inr (i', b))) = .inl t → comp (representative x.1.1) t = comp (representative x.1.1) v := by
    intro i' b t ht
    have := hring i' b i ((runWord s runs)[i])
    rw [ht, hi] at this
    exact (P659.loopKey_iff _ t v).1 this
  refine ⟨comp (representative x.1.1) v, hC, hp, ?_, ?_⟩
  · intro d t ht he
    obtain ⟨q, hq⟩ := P952.ring_complete (fun q => z.disk.dart (e (.inr q)))
      (fun i => (runWord s runs)[i]) hcross (fun i b => by
        have hf := hz.flip (e (.inr (i, b)))
        rw [← hm.1] at hf
        cases b
        · exact ⟨_, hf.symm⟩
        · exact ⟨_, hf.symm⟩) (fun i => by
        rw [hnx, next_ring, ite_eq_left rfl]) hi ((P659.loopKey_iff _ v t).2 he.symm)
    rw [hD] at ht
    have := e.injective (hv.1 (ht.trans hq.symm))
    cases this
  · intro d hd
    obtain ⟨j, b, -, h2, h3⟩ := base_triangle (D := C.filling.2) (E := R.filling.2) (w := runWord s runs) (H.inner_base hd)
    obtain ⟨t, ht⟩ := hcross j b
    refine ⟨t, ?_, hcomp j b t ht⟩
    rw [hD, ← h3, ← hnx, ← h2, ← hnx, P70.tutteNext_cube, ht]

theorem child_name {a : S12.Address} (h1 : a ≠ []) (h2 : a ≠ [0]) : ∃ b i, a = P873.child b i := by
  rcases List.eq_nil_or_concat a with rfl | ⟨b, i, rfl⟩
  · exact absurd rfl h1
  · by_cases hb : b = []
    · subst hb
      cases i with
      | zero => exact absurd rfl h2
      | succ i => exact ⟨[], i, by simp [P873.child]⟩
    · exact ⟨b, i, by simp [P873.child, hb]⟩

/-- **Positive callers which are not root disks are ringed.** -/
theorem caller_ringed {x : PalmSample} (hx : x.2.2.2 = false) {a : S12.Address} (h1 : a ≠ []) (h2 : a ≠ [0]) {c}
    (hc : finiteCaller x a = some c) (hs : c.positive = true) (hp : 0 < c.disk.filling.1) : ∃ L, Ringed c.disk L := by
  have hl := P1311.caller_located hx hc
  obtain ⟨b, i, rfl⟩ := child_name h1 h2
  rw [P873.finiteCaller_child] at hc
  obtain ⟨d, hd, hc⟩ := Option.bind_eq_some_iff.1 hc
  have hm := List.mem_of_getElem? hc
  rw [callerChildren, List.mem_mergeSort, List.mem_append] at hm
  rcases hm with hm | hm
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
    obtain ⟨z, hz, hev⟩ := P659.caller_event_located (P1311.caller_located hx hd) he
    rw [P505.detachedCaller_disk] at hl hp ⊢
    have hq := hev.2.2.2.2
    cases hst : e.step with
    | bridge s j => 
      unfold detachedCaller at hs
      rw [hst] at hs
      dsimp only at hs
      split_ifs at hs <;> cases hs
    | face s runs =>
      cases hi : e.instruction with
      | bridge => rw [hst, hi] at hq; exact hq.elim
      | face => rw [hst, hi] at hq; exact face_ringed hz hev.1 hl hp hq.2.2.1
  · rw [Option.mem_toList] at hm
    rw [P659.terminal_negative hm] at hs; cases hs

end CriticalFK.P1587
#print axioms CriticalFK.P1587.caller_ringed
