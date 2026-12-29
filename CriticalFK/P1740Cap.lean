import CriticalFK.P1257Initial
import CriticalFK.P1257RedContact

/-! P1740, a disk with a red boundary in its joined sphere: the ring flags are exactly the flags at the
cap point; so the cap point is not in the closed disk, and every other crossed side is a side of the
disk. No hypotheses. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1740
open ST1 S03 I01 P490 P1257

variable {p : ℕ} {D : S03.Disk p} {J : JoinedDisk p D}

abbrev mp (J : JoinedDisk p D) : Decorated (ST4.size J.index) := representative J.sample.1

/-- Flags of the ring. -/
def RingFlag (J : JoinedDisk p D) (t : Flag (ST4.size J.index)) : Prop := P490.Ring (D := ⟨p, D⟩) J t

abbrev vtx (J : JoinedDisk p D) (d : Dart (ST4.size J.index)) :=
  (vertexGraph (mp J).1.val).connectedComponentMk d

theorem ring_one (h : Coloured.ExactAt true J) {t} (ht : RingFlag J t) :
    RingFlag J (across (mp J).1.val 1 t) := by
  obtain ⟨⟨i, b⟩, ht⟩ := ht
  have h1 := h.2.1 (.inl t)
  rw [ht] at h1
  cases b
  · exact ⟨_, h1⟩
  · exact ⟨_, h1⟩

theorem ring_seam (h : Coloured.ExactAt true J) {t} (ht : RingFlag J t) :
    RingFlag J (seam (mp J) t) := by
  obtain ⟨⟨i, b⟩, ht⟩ := ht
  cases b
  · exact ⟨_, Initial.ring_seam' (D := ⟨p, D⟩) h ht⟩
  · exact ⟨_, (Initial.ring_seam (D := ⟨p, D⟩) h ht).2⟩

theorem ring_seam_iff (h : Coloured.ExactAt true J) (t) :
    RingFlag J (seam (mp J) t) ↔ RingFlag J t :=
  ⟨fun ht => by have := ring_seam h ht; rwa [P70.seam_involutive] at this, ring_seam h⟩

/-- All primal edges of the ring are closed. -/
theorem ring_closed (h : Coloured.ExactAt true J) {t} (ht : RingFlag J t) : t.1.1 ∉ (mp J).2 := by
  have h1 := Initial.ring_bit (D := ⟨p, D⟩) h ht
  unfold P70.firstFlag at h1
  intro hc
  have hc' : t.1.1 ∈ (P490.mp (D := ⟨p, D⟩) J).2 := hc
  cases hb : t.2 <;> simp [hb, hc'] at h1

theorem seam_two (h : Coloured.ExactAt true J) {t} (ht : RingFlag J t) :
    seam (mp J) t = (t.1, !t.2) := by
  unfold seam; rw [ite_eq_right (ring_closed h ht)]; simp [across]

/-- All ring flags lie at the cap point. -/
theorem ring_vertex (h : Coloured.ExactAt true J) {t} (ht : RingFlag J t) :
    vtx J t.1 = vtx J J.anchor.1 := by
  refine Initial.ring_ind (D := ⟨p, D⟩) h (Q := fun t => vtx J t.1 = vtx J J.anchor.1) rfl ?_ ?_ ht
  · intro t _ hq; exact (P1258.org_across (mp J) t).trans hq
  · intro t ht hq
    have := seam_two h ht
    change vtx J (seam (mp J) t).1 = _
    rw [this]; exact hq

/-- All flags at the cap point are ring flags. -/
theorem ring_of_vertex (h : Coloured.ExactAt true J) {d} (hd : vtx J d = vtx J J.anchor.1) (b : Bool) :
    RingFlag J (d, b) := by
  have both : ∀ {d b}, RingFlag J (d, b) → ∀ b', RingFlag J (d, b') := by
    intro d b hb b'
    have h1 := ring_seam h hb
    rw [seam_two h hb] at h1
    cases b <;> cases b' <;> first | exact hb | exact h1
  obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.eq.1 hd.symm
  have key : ∀ {a d}, (vertexGraph (mp J).1.val).Walk a d → (∀ b, RingFlag J (a, b)) →
      ∀ b, RingFlag J (d, b) := by
    intro a d w
    induction w with
    | nil => exact id
    | @cons u v w hu _ ih =>
      intro ha
      refine ih ?_
      rcases hu.2 with hu | hu
      · have := ring_one h (ha false)
        simp only [across, Fin.isValue, one_ne_zero, ite_false, ite_true, Bool.false_eq_true] at this
        exact both (hu ▸ this)
      · have := ring_one h (ha true)
        simp only [across, Fin.isValue, one_ne_zero, ite_false, ite_true] at this
        rw [← hu, Equiv.symm_apply_apply] at this
        exact both this
  obtain ⟨i, -, hi⟩ := h.2.2.2.2
  exact key w (both (d := J.anchor.1) (b := J.anchor.2) ⟨_, hi⟩) b

/-- A flag which contains the cap point is a ring flag, and the point is its blue corner. -/
theorem ring_of_mem (h : Coloured.ExactAt true J) {t} {q : Triangle}
    (hq : flagInclusion (mp J).1.val t q = capPoint J) : RingFlag J t ∧ q = triangleCorner 0 := by
  have h1 := P266.label_eqv _ (Quotient.exact hq)
  refine ⟨?_, h1.1⟩
  have h2 := h1.2 0 h1.1
  exact ring_of_vertex h (d := t.1) (by simpa [P266.label, -SimpleGraph.ConnectedComponent.eq] using h2) t.2

theorem dart_not_ring {t} {a : DiskDart D} (h : J.darts (.inl t) = .inl (.inl a)) : ¬ RingFlag J t := by
  rintro ⟨y, hy⟩; rw [h] at hy; cases hy

theorem ring_triangle (h : Coloured.ExactAt true J) {t u} (e : triangleOf (mp J) t = triangleOf (mp J) u) :
    RingFlag J t ↔ RingFlag J u := by
  have := Quotient.exact e
  induction this with
  | rel t u hs => rw [← hs]; exact (ring_seam_iff h t).symm
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact (ih (Quotient.sound ‹_›)).symm
  | trans _ _ _ a b ih ih' => exact (ih (Quotient.sound a)).trans (ih' (Quotient.sound b))

/-- **The cap point is not in the closed disk.** -/
theorem cap_notMem_cell (h : Coloured.ExactAt true J) : capPoint J ∉ (Coloured.interiorAt true J).cell := by
  have dart : ∀ {a : DiskDart D} {x}, J.interior.dart a = x → J.darts x = .inl (.inl a) := by
    rintro a x rfl; exact J.darts.apply_symm_apply _
  rintro ((hc | hc) | ⟨h0, -⟩)
  · obtain ⟨t, ht, q, hq⟩ := mem_iUnion₂.1 hc
    obtain ⟨a, -, u, hu, he⟩ := ht
    exact dart_not_ring (dart hu) ((ring_triangle h he).2 (ring_of_mem h hq).1)
  · obtain ⟨a, ha⟩ := mem_iUnion.1 hc
    change _ ∈ tutteSideTrace (mp J) (J.interior.dart a) at ha
    cases hx : J.interior.dart a with
    | inl t =>
      rw [hx] at ha
      obtain ⟨q, -, hq⟩ := ha
      exact dart_not_ring (dart hx) (ring_of_mem h hq).1
    | inr y =>
      rw [hx] at ha
      have key : ∀ q : Triangle, barycentric q (if (triangleFlag (mp J) y).1.1 ∈ (mp J).2 then 2 else 0) = 0 →
          RingFlag J (triangleFlag (mp J) y) → q = triangleCorner 0 → False := by
        intro q hq hr h0
        rw [ite_eq_right (ring_closed h hr), h0] at hq
        simp [barycentric, triangleCorner] at hq
      rcases ha with ⟨q, hq, he⟩ | ⟨q, hq, he⟩
      · exact key q hq (ring_of_mem h he).1 (ring_of_mem h he).2
      · exact key q hq ((ring_seam_iff h _).1 (ring_of_mem h he).1) (ring_of_mem h he).2
  · obtain ⟨i, -, -⟩ := h.2.2.2.2
    have : p = 0 := h0
    have := i.isLt
    omega

/-- **A blue corner which is not the cap point is joined to the red corner of each of its flags by an
edge of the disk.** -/
theorem disk_link (h : Coloured.ExactAt true J) (t : Flag (ST4.size J.index))
    (ht : bluePoint (mp J) t.1 ≠ capPoint J) :
    let r := flagInclusion (mp J).1.val t (triangleCorner 2)
    DiskStep J r (bluePoint (mp J) t.1) ∨ DiskStep J (bluePoint (mp J) t.1) r := by
  intro r
  have hn : ¬ RingFlag J t := fun hr => ht (blue_eq _ (ring_vertex h hr))
  obtain ⟨a, ha⟩ : ∃ a, J.darts (.inl t) = .inl (.inl a) := by
    rcases hx : J.darts (.inl t) with (a | a) | y
    · exact ⟨a, rfl⟩
    · exact Fin.elim0 a
    · exact (hn ⟨y, hx⟩).elim
  have hd : J.interior.dart a = .inl t := by
    change J.darts.symm _ = _
    rw [← ha, Equiv.symm_apply_apply]
  have hb : flagInclusion (mp J).1.val t (triangleCorner 0) = bluePoint (mp J) t.1 :=
    P368.V_eq _ t
  have h0 := P368.side (mp J).1.val 1 t (triangleCorner 0) (by simp [barycentric, triangleCorner])
  have h2 := P368.side (mp J).1.val 1 t (triangleCorner 2) (by simp [barycentric, triangleCorner])
  have hs := P70.across_bit (mp J).1.val 1 t
  cases hc : t.2
  · right
    refine ⟨a, ?_, ?_⟩
    · rw [hd]; simp only [sideOrigin, hc, Bool.false_eq_true, ite_false]; exact hb.symm
    · rw [hd]; simp only [tutteFlip, sideOrigin, hs, hc, Bool.not_false, ite_true]; exact h2.symm
  · left
    refine ⟨a, ?_, ?_⟩
    · rw [hd]; simp only [sideOrigin, hc, ite_true]; rfl
    · rw [hd]; simp only [tutteFlip, sideOrigin, hs, hc, Bool.not_true, Bool.false_eq_true, ite_false]
      exact (h0.trans hb).symm

end CriticalFK.P1740
#print axioms CriticalFK.P1740.cap_notMem_cell
#print axioms CriticalFK.P1740.disk_link
