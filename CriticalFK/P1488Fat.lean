import CriticalFK.P1492Quiet

/-! P1488: sets filled up with the flags all of whose corners they contain. At the end of a recorded chunk
of a ring the side between recorded and omitted triangles has its two CORNERS in the near (or far) set, not
its interior. The filled sets contain the omitted triangles, and stars and quiet sets do not change. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1488
open I01 S03 ST1 P490 P579

variable {n : ℕ+} {M : ST1.Decorated n}

/-- `A` with all flags of the disk whose three corners lie in `A`. -/
def fat (D : EmbeddedDisk M) (A : Set (FlagSphere M.1.val)) : Set (FlagSphere M.1.val) :=
  A ∪ ⋃ (t : Flag n) (_ : t ∈ D.flags ∧ ∀ k, flagInclusion M.1.val t (triangleCorner k) ∈ A),
    range (flagInclusion M.1.val t)

theorem subset_fat (D : EmbeddedDisk M) (A : Set (FlagSphere M.1.val)) : A ⊆ fat D A := subset_union_left

theorem fat_mono (D : EmbeddedDisk M) {A B : Set (FlagSphere M.1.val)} (h : A ⊆ B) : fat D A ⊆ fat D B :=
  union_subset_union h (iUnion_mono fun _ => iUnion_mono' fun ht => ⟨⟨ht.1, fun k => h (ht.2 k)⟩, subset_rfl⟩)

theorem flag_fat {D : EmbeddedDisk M} {A : Set (FlagSphere M.1.val)} {t : Flag n} (ht : t ∈ D.flags)
    (h : ∀ k, flagInclusion M.1.val t (triangleCorner k) ∈ A) : range (flagInclusion M.1.val t) ⊆ fat D A :=
  fun _ hx => .inr (mem_iUnion₂.2 ⟨t, ⟨ht, h⟩, hx⟩)

/-- A point of a triangle is a corner, or in the interior of one side, or in the interior. -/
theorem point_cases (p : Triangle) : (∃ k, p = triangleCorner k) ∨
    (∃ i, barycentric p i = 0 ∧ ∀ j, j ≠ i → barycentric p j ≠ 0) ∨ ∀ j, barycentric p j ≠ 0 := by
  have hs : barycentric p 0 + barycentric p 1 + barycentric p 2 = 1 := by
    change 1 - p.val.1 - p.val.2 + p.val.1 + p.val.2 = 1; ring
  have h1 : barycentric p 1 = p.val.1 := rfl
  have h2 : barycentric p 2 = p.val.2 := rfl
  have key : ∀ k : Fin 3, (∀ j, j ≠ k → barycentric p j = 0) → p = triangleCorner k := by
    intro k hk
    apply Subtype.ext
    apply Prod.ext <;> fin_cases k <;> simp only [triangleCorner] <;> simp <;>
      [have a := hk 1 (by decide); (have a := hk 0 (by decide); have b := hk 2 (by decide));
       have a := hk 1 (by decide); have a := hk 2 (by decide); have a := hk 2 (by decide);
       (have a := hk 0 (by decide); have b := hk 1 (by decide))] <;> linarith
  by_cases a : barycentric p 0 = 0 <;> by_cases b : barycentric p 1 = 0 <;> by_cases c : barycentric p 2 = 0
  · rw [a, b, c] at hs; norm_num at hs
  · exact .inl ⟨2, key 2 fun j hj => by fin_cases j <;> simp_all⟩
  · exact .inl ⟨1, key 1 fun j hj => by fin_cases j <;> simp_all⟩
  · exact .inr (.inl ⟨0, a, fun j hj => by fin_cases j <;> simp_all⟩)
  · exact .inl ⟨0, key 0 fun j hj => by fin_cases j <;> simp_all⟩
  · exact .inr (.inl ⟨1, b, fun j hj => by fin_cases j <;> simp_all⟩)
  · exact .inr (.inl ⟨2, c, fun j hj => by fin_cases j <;> simp_all⟩)
  · exact .inr (.inr fun j => by fin_cases j <;> assumption)

/-- A point in the interior of a side is read in two flags only, at the same place. -/
theorem side_unique {t u : Flag n} {p q : Triangle} {i : Fin 3} (hi : barycentric p i = 0)
    (hj : ∀ j, j ≠ i → barycentric p j ≠ 0) (he : flagInclusion M.1.val t p = flagInclusion M.1.val u q) :
    q = p ∧ (u = t ∨ u = across M.1.val i t) := by
  refine (P84.glue_lift M (Q := fun z => z.2 = p ∧ (z.1 = t ∨ z.1 = across M.1.val i t))
    (fun v r j hr => ?_) (Quotient.exact he)).mp ⟨rfl, .inl rfl⟩
  rintro ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  subst h1
  have : j = i := by by_contra h; exact hj j h hr
  subst this
  refine ⟨rfl, ?_⟩
  rcases h2 with rfl | rfl
  · exact .inr rfl
  · exact .inl (P70.across_involutive _ _ _)

theorem inner_unique {t u : Flag n} {p q : Triangle} (hj : ∀ j, barycentric p j ≠ 0)
    (he : flagInclusion M.1.val t p = flagInclusion M.1.val u q) : q = p ∧ u = t := by
  refine (P84.glue_lift M (Q := fun z => z.2 = p ∧ z.1 = t)
    (fun v r j hr => ?_) (Quotient.exact he)).mp ⟨rfl, rfl⟩
  rintro ⟨h1, h2⟩
  dsimp only at h1
  subst h1
  exact (hj j hr).elim

theorem corner_side {i k : Fin 3} (h : k ≠ i) : barycentric (triangleCorner k) i = 0 := by
  rw [bary_corner, ite_eq_right h]

theorem other (i : Fin 3) : ∃ k : Fin 3, k ≠ i := ⟨i + 1, by fin_cases i <;> decide⟩

section Meet
variable {D : EmbeddedDisk M} {A : Set (FlagSphere M.1.val)}

/-- A flag which meets the filled set meets the set. -/
theorem flag_meet {u : Flag n} (h : (range (flagInclusion M.1.val u) ∩ fat D A).Nonempty) :
    (range (flagInclusion M.1.val u) ∩ A).Nonempty := by
  obtain ⟨x, ⟨q, rfl⟩, h | h⟩ := h
  · exact ⟨_, ⟨q, rfl⟩, h⟩
  obtain ⟨t, ⟨-, ht⟩, p, he⟩ := mem_iUnion₂.1 h
  rcases point_cases p with ⟨k, rfl⟩ | ⟨i, hi, hj⟩ | hj
  · exact ⟨_, ⟨q, rfl⟩, he ▸ ht k⟩
  · obtain ⟨k, hk⟩ := other i
    obtain ⟨-, rfl | rfl⟩ := side_unique hi hj he
    · exact ⟨_, ⟨_, rfl⟩, ht k⟩
    · exact ⟨_, ⟨_, glue_eq M t i (corner_side hk)⟩, ht k⟩
  · obtain ⟨-, rfl⟩ := inner_unique hj he
    exact ⟨_, ⟨_, rfl⟩, ht 0⟩

/-- The same for one side of a flag. -/
theorem side_meet {u : Flag n} {i : Fin 3} (h : (flagInclusion M.1.val u '' {p | barycentric p i = 0} ∩ fat D A).Nonempty) :
    (flagInclusion M.1.val u '' {p | barycentric p i = 0} ∩ A).Nonempty := by
  obtain ⟨x, ⟨q, hq, rfl⟩, h | h⟩ := h
  · exact ⟨_, ⟨q, hq, rfl⟩, h⟩
  obtain ⟨t, ⟨-, ht⟩, p, he⟩ := mem_iUnion₂.1 h
  rcases point_cases p with ⟨k, rfl⟩ | ⟨j, hi, hj⟩ | hj
  · exact ⟨_, ⟨q, hq, rfl⟩, he ▸ ht k⟩
  · obtain ⟨rfl, h1⟩ := side_unique hi hj he
    have : i = j := by by_contra h; exact hj i h hq
    subst this
    obtain ⟨k, hk⟩ := other i
    rcases h1 with rfl | rfl
    · exact ⟨_, ⟨_, corner_side hk, rfl⟩, ht k⟩
    · exact ⟨_, ⟨_, corner_side hk, glue_eq M t i (corner_side hk)⟩, ht k⟩
  · obtain ⟨rfl, -⟩ := inner_unique hj he
    exact (hj i hq).elim

theorem trace_meet {s : TutteSide M} (h : (tutteSideTrace M s ∩ fat D A).Nonempty) : (tutteSideTrace M s ∩ A).Nonempty := by
  rcases s with t | q
  · exact side_meet h
  · obtain ⟨x, hx | hx, h⟩ := h
    · exact (side_meet ⟨x, hx, h⟩).mono (inter_subset_inter_left _ subset_union_left)
    · exact (side_meet ⟨x, hx, h⟩).mono (inter_subset_inter_left _ subset_union_right)

/-- Stars do not see the filling. -/
theorem star_fat : starHull D (fat D A) = starHull D A := by
  refine Subset.antisymm ?_ (starHull_mono D (subset_fat D A))
  rintro x ((hx | hx) | hx)
  · rcases hx with hx | hx
    · exact subset_starHull D _ hx
    · obtain ⟨t, ⟨h1, h2⟩, hx⟩ := mem_iUnion₂.1 hx
      exact P1492.star_flag h1 ⟨_, ⟨_, rfl⟩, h2 0⟩ hx
  · obtain ⟨t, ⟨h1, h2⟩, hx⟩ := mem_iUnion₂.1 hx
    exact P1492.star_flag h1 (flag_meet h2) hx
  · obtain ⟨a, h, hx⟩ := mem_iUnion₂.1 hx
    exact P1492.star_side (trace_meet h) hx

theorem disjoint_fat {B S : Set (FlagSphere M.1.val)}
    (h1 : ∀ A, (S ∩ fat D A).Nonempty → (S ∩ A).Nonempty) : Disjoint S (fat D A ∪ fat D B) ↔ Disjoint S (A ∪ B) := by
  have key : ∀ A, Disjoint S (fat D A) ↔ Disjoint S A := fun A =>
    ⟨fun h => h.mono_right (subset_fat D A), fun h => by
      by_contra h2
      exact not_disjoint_iff_nonempty_inter.2 (h1 A (not_disjoint_iff_nonempty_inter.1 h2)) h⟩
  rw [disjoint_union_right, disjoint_union_right, key, key]

variable {B : Set (FlagSphere M.1.val)}

theorem quietFlags_fat : quietFlags D (fat D A ∪ fat D B) = quietFlags D (A ∪ B) := by
  ext t
  exact and_congr_right fun _ => disjoint_fat fun _ => flag_meet

theorem half_meet {d : Dart n} (h : (edgeHalf M d ∩ fat D A).Nonempty) : (edgeHalf M d ∩ A).Nonempty := side_meet h

theorem part_meet {red : Bool} {d : Dart n} (h : (P579.part M red d ∩ fat D A).Nonempty) :
    (P579.part M red d ∩ A).Nonempty := by
  cases red
  · obtain ⟨x, hx | hx, h⟩ := h
    · exact (half_meet ⟨x, hx, h⟩).mono (inter_subset_inter_left _ subset_union_left)
    · exact (half_meet ⟨x, hx, h⟩).mono (inter_subset_inter_left _ subset_union_right)
  · exact half_meet h

theorem quietDarts_fat (red : Bool) : quietDarts red D (fat D A ∪ fat D B) = quietDarts red D (A ∪ B) := by
  ext d
  exact and_congr_right fun _ => disjoint_fat fun _ => part_meet

/-- What is quiet does not see the filling. -/
theorem quiet_fat (red : Bool) : quiet red D (fat D A ∪ fat D B) = quiet red D (A ∪ B) := by
  have h : ∀ a, Disjoint (tutteSideTrace M (D.dart a)) (fat D A ∪ fat D B) ↔ Disjoint (tutteSideTrace M (D.dart a)) (A ∪ B) :=
    fun a => disjoint_fat fun _ => trace_meet
  unfold quiet quietSides
  rw [quietFlags_fat, quietDarts_fat]
  simp only [h]

theorem fat_closed (hA : IsClosed A) : IsClosed (fat D A) :=
  hA.union (isClosed_iUnion_of_finite fun t => isClosed_iUnion_of_finite fun _ => P1492.range_closed t)

theorem fat_cell (h : A ⊆ D.cell) : fat D A ⊆ D.cell :=
  union_subset h (iUnion₂_subset fun _ ht => P1487.flag_cell ht.1)

end Meet

#print axioms quiet_fat
#print axioms star_fat

end CriticalFK.P1488
