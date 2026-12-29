import CriticalFK.I01DefsPeeling
import CriticalFK.P84Region
import CriticalFK.P84Area

/-! P490: initial vertices of Tutte darts on the flag sphere; segments in one flag. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P490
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

/-! Segments. -/

theorem triangle_convex : Convex ℝ triangleSet := by
  rintro ⟨a, b⟩ ⟨h1, h2, h3⟩ ⟨c, d⟩ ⟨h4, h5, h6⟩ x y hx hy hxy
  simp only [triangleSet, mem_ofPred_eq, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] at *
  refine ⟨by positivity, by positivity, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left h3 hx, mul_le_mul_of_nonneg_left h6 hy]

/-- Two points of one flag are joined by the segment. -/
theorem pt_joined {S : Set (FlagSphere M.1.val)} {t : Flag n} {p q : Triangle}
    (h : ∀ r : Triangle, r.val ∈ segment ℝ p.val q.val → pt M t r ∈ S) : JoinedIn S (pt M t p) (pt M t q) := by
  let f : unitInterval → Triangle := fun s => ⟨AffineMap.lineMap p.val q.val s.val,
    triangle_convex.lineMap_mem p.2 q.2 s.2⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact (AffineMap.lineMap_continuous (R := ℝ)).comp continuous_subtype_val
  refine ⟨⟨⟨fun s => pt M t (f s), (P84.inclusion_continuous M.1.val t).comp hf⟩, ?_, ?_⟩, fun s => h _ ?_⟩
  · exact congrArg (pt M t) (Subtype.ext (by simp [f]))
  · exact congrArg (pt M t) (Subtype.ext (by simp [f]))
  · rw [segment_eq_image_lineMap]; exact ⟨s.val, s.2, rfl⟩

theorem joined_component {X : Type*} [TopologicalSpace X] {F G : Set X} {x y : X} (h : JoinedIn F x y) (hFG : F ⊆ G) :
    y ∈ connectedComponentIn G x :=
  (isPreconnected_range h.somePath.continuous).subset_connectedComponentIn ⟨0, h.somePath.source⟩
    (by rintro _ ⟨s, rfl⟩; exact hFG (h.somePath_mem s)) ⟨1, h.somePath.target⟩

theorem seg_snd {p q r : Triangle} (h : r.val ∈ segment ℝ p.val q.val) {a : ℝ} (hp : p.val.2 ≤ a) (hq : q.val.2 ≤ a) :
    r.val.2 ≤ a := by
  obtain ⟨x, y, hx, hy, hxy, h⟩ := h
  rw [← h]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left hp hx
  have h2 := mul_le_mul_of_nonneg_left hq hy
  have h3 : x * a + y * a = a := by rw [← add_mul, hxy, one_mul]
  linarith

/-- The base of a triangle joins the two ends of its dart; it lies in the two flags `t`, `seam t`. -/
theorem base_joined {S : Set (FlagSphere M.1.val)} (q : TutteTriangle M)
    (h : ∀ r : Triangle, (Occ' M (triangleFlag M q) → r.val.2 = 0) →
      pt M (triangleFlag M q) r ∈ S ∧ pt M (seam M (triangleFlag M q)) r ∈ S) :
    JoinedIn S (sideOrigin M (.inr q)) (sideOrigin M (tutteFlip M (.inr q))) := by
  rw [← origin_end]
  change JoinedIn S _ (sideOrigin M (.inl (triangleFlag M q)))
  rw [origin_inr, origin_inl]
  have h0 := P70.triangleFlag_first M q
  generalize triangleFlag M q = t at h h0 ⊢
  have h1 := (first_iff M t).1 h0
  have hm : pt M (seam M t) (triangleCorner 1) = pt M t (triangleCorner 1) := by
    unfold seam; split_ifs <;> exact corner_eq M t (by decide)
  have key : ∀ r : Triangle, r.val ∈ segment ℝ (triangleCorner (cr t.2)).val (triangleCorner 1).val →
      (Occ' M t → r.val.2 = 0) := by
    intro r hr ho
    have hb : t.2 = false := h1.2 ho
    rw [hb] at hr
    refine le_antisymm (seg_snd hr (by simp [triangleCorner]) (by simp [triangleCorner])) r.2.2.1
  refine JoinedIn.trans (y := pt M t (triangleCorner 1)) ?_ ?_
  · rw [← hm]; exact pt_joined M fun r hr => (h r (key r hr)).2
  · refine (pt_joined M fun r hr => ?_).symm
    exact (h r (key r hr)).1
end CriticalFK.P490
