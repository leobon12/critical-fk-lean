import CriticalFK.I01DefsPeeling
import CriticalFK.P84Region
import CriticalFK.P84Area

/-! P490: initial vertices of Tutte darts on the flag sphere; segments in one flag. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P491.Vertex
open ST1 S03 I01

variable {n : ℕ+} (M : Decorated n)

abbrev pt (t : Flag n) (p : Triangle) : FlagSphere M.1.val := flagInclusion M.1.val t p

theorem glue_eq (t : Flag n) {p : Triangle} (i : Fin 3) (h : barycentric p i = 0) :
    pt M (across M.1.val i t) p = pt M t p :=
  (Quotient.sound (Relation.EqvGen.rel _ _ ⟨i, h, rfl⟩)).symm

theorem bary_corner (i j : Fin 3) : barycentric (triangleCorner i) j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [barycentric, triangleCorner]

theorem corner_eq (t : Flag n) {i j : Fin 3} (h : i ≠ j) :
    pt M (across M.1.val j t) (triangleCorner i) = pt M t (triangleCorner i) :=
  glue_eq M t j (by rw [bary_corner, ite_eq_right h])

/-- Occupied edge. -/
abbrev Occ' (t : Flag n) : Prop := t.1.1 ∈ M.2

/-- The corner of the initial vertex of a flag. -/
abbrev cr (b : Bool) : Fin 3 := if b then 2 else 0

theorem origin_inl (t : Flag n) : sideOrigin M (.inl t) = pt M t (triangleCorner (cr t.2)) := rfl
theorem origin_inr (q : TutteTriangle M) : sideOrigin M (.inr q) =
    pt M (seam M (triangleFlag M q)) (triangleCorner (cr (triangleFlag M q).2)) := rfl

theorem first_iff (t : Flag n) : P70.firstFlag M t ↔ (t.2 = false ↔ t.1.1 ∈ M.2) := by
  unfold P70.firstFlag
  cases t.2 <;> by_cases h : t.1.1 ∈ M.2 <;> simp [h]

/-- A triangle, seen from its first flag: along the base the corner of the initial vertices is kept. -/
theorem base_corner {t : Flag n} (ht : P70.firstFlag M t) :
    pt M (P70.otherSeam M t) (triangleCorner (cr t.2)) = pt M t (triangleCorner (cr t.2)) := by
  have h1 := (first_iff M t).1 ht
  unfold P70.otherSeam
  cases hb : t.2
  · rw [ite_eq_left (h1.1 hb)]; exact corner_eq M t (by decide)
  · have : t.1.1 ∉ M.2 := fun h => by have := h1.2 h; rw [hb] at this; cases this
    rw [ite_eq_right this]; exact corner_eq M t (by decide)

theorem seam_corner {t : Flag n} (ht : P70.firstFlag M t) :
    pt M (seam M t) (triangleCorner (cr (!t.2))) = pt M t (triangleCorner (cr (!t.2))) := by
  have h1 := (first_iff M t).1 ht
  unfold seam
  cases hb : t.2
  · rw [ite_eq_left (h1.1 hb)]; exact corner_eq M t (by decide)
  · have : t.1.1 ∉ M.2 := fun h => by have := h1.2 h; rw [hb] at this; cases this
    rw [ite_eq_right this]; exact corner_eq M t (by decide)

theorem one_corner (t : Flag n) (b : Bool) :
    pt M (across M.1.val 1 t) (triangleCorner (cr b)) = pt M t (triangleCorner (cr b)) := by
  cases b <;> exact corner_eq M t (by decide)

/-- The vertex is kept by a turn. -/
theorem origin_turn (x : TutteSide M) : sideOrigin M (tutteNext M (tutteFlip M x)) = sideOrigin M x := by
  rcases x with t | q
  · change sideOrigin M (tutteNext M (.inl (across M.1.val 1 t))) = pt M t (triangleCorner (cr t.2))
    rw [← one_corner]
    have hb : (across M.1.val 1 t).2 = !t.2 := P70.across_bit _ _ _
    have hb' : t.2 = !(across M.1.val 1 t).2 := by rw [hb, Bool.not_not]
    by_cases h : P70.firstFlag M (across M.1.val 1 t)
    · have h1 : tutteNext M (.inl (across M.1.val 1 t)) = .inl (seam M (across M.1.val 1 t)) := ite_eq_left h
      rw [h1, origin_inl, P70.seam_bit, ← hb', hb']
      exact seam_corner M h
    · have h1 : tutteNext M (.inl (across M.1.val 1 t)) = .inr (triangleOf M (across M.1.val 1 t)) := ite_eq_right h
      rw [h1, origin_inr, P70.triangleFlag_of_second M _ h, P70.seam_involutive, P70.seam_bit, ← hb']
  · change sideOrigin M (.inl (triangleFlag M (triangleOf M (P70.otherSeam M (triangleFlag M q))))) = _
    rw [P70.triangleFlag_otherSeam, origin_inl, origin_inr, ← P70.otherSeam_seam]
    have h := P70.triangleFlag_first M q
    generalize triangleFlag M q = t at h
    have h1 := (first_iff M t).1 h
    unfold P70.otherSeam
    rw [P70.seam_edge]
    cases hb : t.2
    · rw [ite_eq_left (h1.1 hb), P70.across_bit, P70.seam_bit, hb]; exact corner_eq M _ (i := 0) (j := 2) (by decide)
    · have : t.1.1 ∉ M.2 := fun h => by have := h1.2 h; rw [hb] at this; cases this
      rw [ite_eq_right this, P70.across_bit, P70.seam_bit, hb]; exact corner_eq M _ (i := 2) (j := 0) (by decide)

/-- The end of a dart, in two ways. -/
theorem origin_end (x : TutteSide M) : sideOrigin M (tutteNext M x) = sideOrigin M (tutteFlip M x) := by
  have := origin_turn M (tutteFlip M x)
  rwa [P70.tutteFlip_involutive] at this

/-- The two ends of a crossed dart are corners of its flag. -/
theorem flip_origin (t : Flag n) : sideOrigin M (tutteFlip M (.inl t)) = pt M t (triangleCorner (cr (!t.2))) := by
  change pt M (across M.1.val 1 t) _ = _
  rw [P70.across_bit]; exact one_corner M t _

end CriticalFK.P491.Vertex
