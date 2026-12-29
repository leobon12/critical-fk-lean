import CriticalFK.F01Triangle

/-! The equivalence classes of the triangle quotient away from its vertices. -/

noncomputable section
open Set

namespace CriticalFK.F01

def IsCorner (p : Triangle) : Prop := ∃ j : Fin 3, p = corner j

def IsInterior (p : Triangle) : Prop :=
  0 < p.val.1 ∧ 0 < p.val.2 ∧ p.val.1 + p.val.2 < 1

theorem edge_zero (j : Fin 3) : edge j ⟨0, by norm_num⟩ = corner j := by
  fin_cases j <;> apply Subtype.ext <;> simp [edge, corner]

theorem edge_one (j : Fin 3) : edge j ⟨1, by norm_num⟩ = corner (j + 1) := by
  fin_cases j <;> apply Subtype.ext <;> norm_num [edge, corner]

theorem edge_injective (j : Fin 3) : Function.Injective (edge j) := by
  intro t u h
  apply Subtype.ext
  have h₁ := congrArg (fun p : Triangle => p.val.1) h
  have h₂ := congrArg (fun p : Triangle => p.val.2) h
  fin_cases j <;> simp only [edge] at h₁ h₂
  · exact h₁
  · exact h₂
  · linarith

theorem edge_isCorner_iff (j : Fin 3) (t : Interval) :
    IsCorner (edge j t) ↔ t.val = 0 ∨ t.val = 1 := by
  constructor
  · rintro ⟨k, h⟩
    have h₁ := congrArg (fun p : Triangle => p.val.1) h
    have h₂ := congrArg (fun p : Triangle => p.val.2) h
    fin_cases j <;> fin_cases k <;> simp only [edge, corner] at h₁ h₂
    all_goals first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
  · rintro (h | h)
    · have ht : t = ⟨0, by norm_num⟩ := Subtype.ext h
      rw [ht, edge_zero]
      exact ⟨j, rfl⟩
    · have ht : t = ⟨1, by norm_num⟩ := Subtype.ext h
      rw [ht, edge_one]
      exact ⟨j + 1, rfl⟩

theorem edge_eq_edge_side {i j : Fin 3} {t u : Interval}
    (h : edge i t = edge j u) : i = j ∨ t.val = 0 ∨ t.val = 1 := by
  have h₁ := congrArg (fun p : Triangle => p.val.1) h
  have h₂ := congrArg (fun p : Triangle => p.val.2) h
  fin_cases i <;> fin_cases j
  all_goals first
    | exact Or.inl rfl
    | (right; simp only [edge] at h₁ h₂
       first | exact Or.inl (by linarith) | exact Or.inr (by linarith))

theorem edge_rep_unique {i j : Fin 3} {t u : Interval}
    (h : edge i t = edge j u) (ht : ¬ IsCorner (edge i t)) : i = j ∧ t = u := by
  have hij : i = j := (edge_eq_edge_side h).resolve_right ((edge_isCorner_iff i t).not.mp ht)
  subst j
  exact ⟨rfl, edge_injective i h⟩

theorem corner_reverse_iff (i j : Fin 3) (t : Interval) :
    IsCorner (edge i t) ↔ IsCorner (edge j (reverseParam t)) := by
  rw [edge_isCorner_iff, edge_isCorner_iff]
  change t.val = 0 ∨ t.val = 1 ↔ 1 - t.val = 0 ∨ 1 - t.val = 1
  constructor <;> rintro (h | h)
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

theorem edge_not_interior (i : Fin 3) (t : Interval) : ¬ IsInterior (edge i t) := by
  fin_cases i <;> simp [IsInterior, edge]

theorem interior_not_corner {p : Triangle} (hp : IsInterior p) : ¬ IsCorner p := by
  rintro ⟨i, rfl⟩
  fin_cases i <;> simp [IsInterior, corner] at hp

theorem exists_edge_of_not_interior {p : Triangle} (hp : ¬ IsInterior p) :
    ∃ i t, p = edge i t := by
  by_cases hv : p.val.2 = 0
  · refine ⟨0, ⟨p.val.1, p.property.1, ?_⟩, ?_⟩
    · linarith [p.property.2.2]
    · apply Subtype.ext
      exact Prod.ext rfl hv
  by_cases hu : p.val.1 = 0
  · refine ⟨2, ⟨1 - p.val.2, ?_, ?_⟩, ?_⟩
    · linarith [p.property.2.2]
    · linarith [p.property.2.1]
    · apply Subtype.ext
      exact Prod.ext hu (by simp [edge])
  have hs : p.val.1 + p.val.2 = 1 := by
    have h₁ : 0 < p.val.1 := lt_of_le_of_ne p.property.1 (Ne.symm hu)
    have h₂ : 0 < p.val.2 := lt_of_le_of_ne p.property.2.1 (Ne.symm hv)
    have h₃ : ¬ p.val.1 + p.val.2 < 1 := fun h => hp ⟨h₁, h₂, h⟩
    linarith [p.property.2.2]
  refine ⟨1, ⟨p.val.2, p.property.2.1, ?_⟩, ?_⟩
  · linarith [p.property.1]
  · apply Subtype.ext
    exact Prod.ext (by dsimp [edge]; linarith) rfl

namespace SidePairing
variable {n : ℕ} (P : SidePairing n)

theorem rel_symm {x y : Fin n × Triangle} (h : P.Rel x y) : P.Rel y x := by
  obtain ⟨s, t, rfl, rfl⟩ := h
  refine ⟨P.pair s, reverseParam t, rfl, ?_⟩
  rw [P.involutive, reverseParam_involutive]

theorem rel_corner_iff {x y : Fin n × Triangle} (h : P.Rel x y) :
    IsCorner x.2 ↔ IsCorner y.2 := by
  obtain ⟨s, t, rfl, rfl⟩ := h
  exact corner_reverse_iff _ _ _

theorem eqv_corner_iff {x y : Fin n × Triangle}
    (h : Relation.EqvGen P.Rel x y) : IsCorner x.2 ↔ IsCorner y.2 := by
  induction h with
  | rel x y h => exact P.rel_corner_iff h
  | refl x => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz

theorem rel_interior_false {x y : Fin n × Triangle} (h : P.Rel x y)
    (hx : IsInterior x.2) : False := by
  obtain ⟨s, t, rfl, rfl⟩ := h
  exact edge_not_interior _ _ hx

theorem rel_rel_eq {x y z : Fin n × Triangle} (hx : ¬ IsCorner x.2)
    (hxy : P.Rel x y) (hyz : P.Rel y z) : x = z := by
  have hy : ¬ IsCorner y.2 := (P.rel_corner_iff hxy).not.mp hx
  obtain ⟨s, t, rfl, rfl⟩ := hxy
  obtain ⟨s', u, hy', rfl⟩ := hyz
  have hface := congrArg Prod.fst hy'
  have hedge := congrArg Prod.snd hy'
  obtain ⟨hside, hparam⟩ := edge_rep_unique hedge hy
  have hs : P.pair s = s' := Prod.ext hface hside
  rw [← hs, P.involutive, ← hparam, reverseParam_involutive]

theorem eqv_regular_iff {x y : Fin n × Triangle} (hx : ¬ IsCorner x.2) :
    Relation.EqvGen P.Rel x y ↔ x = y ∨ P.Rel x y := by
  constructor
  · intro h
    induction h with
    | rel x y h => exact Or.inr h
    | refl x => exact Or.inl rfl
    | symm x y h ih =>
        have hy := (P.eqv_corner_iff h).not.mpr hx
        rcases ih hy with he | hr
        · exact Or.inl he.symm
        · exact Or.inr (P.rel_symm hr)
    | trans x y z hxy hyz ihxy ihyz =>
        have hy := (P.eqv_corner_iff hxy).not.mp hx
        rcases ihxy hx with rfl | hrxy
        · exact ihyz hy
        rcases ihyz hy with rfl | hryz
        · exact Or.inr hrxy
        · exact Or.inl (P.rel_rel_eq hx hrxy hryz)
  · rintro (rfl | h)
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ h

theorem face_mem_vertices_iff (i : Fin n) (p : Triangle) :
    P.face i p ∈ P.vertices ↔ IsCorner p := by
  constructor
  · rintro ⟨⟨j, k⟩, h⟩
    have he : Relation.EqvGen P.Rel (j, corner k) (i, p) := Quotient.exact h
    exact (P.eqv_corner_iff he).mp ⟨k, rfl⟩
  · rintro ⟨j, rfl⟩
    exact P.face_corner_mem_vertices i j

theorem face_eq_iff_of_regular {i j : Fin n} {p q : Triangle} (hp : ¬ IsCorner p) :
    P.face i p = P.face j q ↔ (i, p) = (j, q) ∨ P.Rel (i, p) (j, q) := by
  exact Quotient.eq.trans (P.eqv_regular_iff hp)

theorem face_eq_iff_of_interior {i j : Fin n} {p q : Triangle} (hp : IsInterior p) :
    P.face i p = P.face j q ↔ i = j ∧ p = q := by
  rw [P.face_eq_iff_of_regular (interior_not_corner hp)]
  constructor
  · rintro (h | h)
    · exact Prod.mk.inj h
    · exact (P.rel_interior_false h hp).elim
  · rintro ⟨rfl, rfl⟩
    exact Or.inl rfl

end SidePairing
end CriticalFK.F01
