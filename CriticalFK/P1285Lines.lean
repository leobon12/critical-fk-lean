import CriticalFK.I01DefsPolygonal
import CriticalFK.P490Flag

/-! P1285: rational lines between two corners of one original flag, and the
base edge of a Tutte triangle drawn with two such lines in either direction. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1285
open I01 S03 ST1 P490

theorem numbered_flagNumber {n : ℕ} (t : Flag (ST4.size n)) :
    numberedFlag n (flagNumber t) = t := by
  obtain ⟨⟨⟨i, hi⟩, b⟩, c⟩ := t
  have hi' : i < n + 1 := hi
  have h1 : flagNumber (⟨⟨⟨i, hi⟩, b⟩, c⟩ : Flag (ST4.size n)) / 4 = i := by
    cases b <;> cases c <;> simp [flagNumber] <;> omega
  have h2 : decide (flagNumber (⟨⟨⟨i, hi⟩, b⟩, c⟩ : Flag (ST4.size n)) / 2 % 2 = 1) = b := by
    cases b <;> cases c <;> simp [flagNumber] <;> omega
  have h3 : decide (flagNumber (⟨⟨⟨i, hi⟩, b⟩, c⟩ : Flag (ST4.size n)) % 2 = 1) = c := by
    cases b <;> cases c <;> simp [flagNumber] <;> omega
  unfold numberedFlag dartOf
  rw [h2, h3]
  refine Prod.ext (Prod.ext (Fin.ext ?_) rfl) rfl
  change flagNumber _ / 4 % (n + 1) = i
  rw [h1, Nat.mod_eq_of_lt hi']

theorem flagNumber_lt {n : ℕ} (t : Flag (ST4.size n)) : flagNumber t < 4 * (n + 1) := by
  obtain ⟨⟨⟨i, hi⟩, b⟩, c⟩ := t
  have hi' : i < n + 1 := hi
  cases b <;> cases c <;> simp [flagNumber] <;> omega

/-- The corners in rational coordinates. -/
def rc (i : Fin 3) : RationalTriangle := if i = 0 then (0,0) else if i = 1 then (1,0) else (0,1)

theorem rc_mem (i : Fin 3) : 0 ≤ (rc i).1 ∧ 0 ≤ (rc i).2 ∧ (rc i).1 + (rc i).2 ≤ 1 := by
  fin_cases i <;> norm_num [rc]

theorem line_zero (i j : Fin 3) : lineTriangle (rc i) (rc j) 0 = triangleCorner i := by
  fin_cases i <;> fin_cases j <;>
    simp [lineTriangle, triangleFrom, rc, triangleCorner, triangleSet]

theorem line_one (i j : Fin 3) : lineTriangle (rc i) (rc j) 1 = triangleCorner j := by
  fin_cases i <;> fin_cases j <;>
    simp [lineTriangle, triangleFrom, rc, triangleCorner, triangleSet]

theorem line_val (i j : Fin 3) (t : ℝ) : ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧
    (lineTriangle (rc i) (rc j) t).val =
      ((1-u)*((rc i).1:ℝ)+u*((rc j).1:ℝ), (1-u)*((rc i).2:ℝ)+u*((rc j).2:ℝ)) := by
  have h0 : (0:ℝ) ≤ max 0 (min 1 t) := le_max_left _ _
  have h1 : max 0 (min 1 t) ≤ (1:ℝ) := max_le zero_le_one (min_le_left _ _)
  refine ⟨_, h0, h1, ?_⟩
  have hm : ((1-max 0 (min 1 t))*((rc i).1:ℝ)+max 0 (min 1 t)*((rc j).1:ℝ),
      (1-max 0 (min 1 t))*((rc i).2:ℝ)+max 0 (min 1 t)*((rc j).2:ℝ)) ∈ triangleSet := by
    generalize max 0 (min 1 t) = u at h0 h1
    fin_cases i <;> fin_cases j <;> simp [rc, triangleSet] <;>
      (constructor <;> linarith)
  simp only [lineTriangle, triangleFrom, dite_eq_left hm]

/-- A line between two corners stays on the side opposite the third one. -/
theorem line_side {i j k : Fin 3} (hi : k ≠ i) (hj : k ≠ j) (t : ℝ) :
    barycentric (lineTriangle (rc i) (rc j) t) k = 0 := by
  obtain ⟨u, -, -, h⟩ := line_val i j t
  unfold barycentric
  rw [h]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [rc] at hi hj ⊢

variable {n : ℕ} (s : ST1.Sample (ST4.size n))

/-- The line from corner i to corner j of the flag t. -/
def ln (t : Flag (ST4.size n)) (i j : Fin 3) : FlagLine := (flagNumber t, rc i, rc j)

abbrev pl (x : FlagSphere (representative s.1).1.val) : Sphere :=
  ST4.uniformization (representative s.1).1 s.2 x

theorem ln_point (t : Flag (ST4.size n)) (i j : Fin 3) (u : ℝ) :
    flagLinePoint s (ln t i j) u =
      pl s (pt (representative s.1) t (lineTriangle (rc i) (rc j) u)) := by
  unfold flagLinePoint ln
  rw [numbered_flagNumber]

theorem ln_zero (t : Flag (ST4.size n)) (i j : Fin 3) :
    flagLinePoint s (ln t i j) 0 = pl s (pt (representative s.1) t (triangleCorner i)) := by
  rw [ln_point, line_zero]

theorem ln_one (t : Flag (ST4.size n)) (i j : Fin 3) :
    flagLinePoint s (ln t i j) 1 = pl s (pt (representative s.1) t (triangleCorner j)) := by
  rw [ln_point, line_one]

theorem poly_zero {w : PolygonalCode} (hw : w ≠ []) (b : Sphere) :
    polygonalPoint s b w 0 = flagLinePoint s (w[0]?.getD (0,(0,0),(0,0))) 0 := by
  simp [polygonalPoint, hw]

theorem poly_one {w : PolygonalCode} (hw : w ≠ []) (b : Sphere) :
    polygonalPoint s b w 1 = flagLinePoint s (w[w.length-1]?.getD (0,(0,0),(0,0))) 1 := by
  have h : 1 ≤ w.length := List.length_pos_iff.mpr hw
  have h2 : ((w.length : ℝ) - ((w.length - 1 : ℕ) : ℝ)) = 1 := by
    rw [Nat.cast_sub h]; simp
  simp [polygonalPoint, hw, h2]

theorem poly_mem {w : PolygonalCode} (hw : w ≠ []) (b : Sphere) (t : ℝ) :
    ∃ a ∈ w, ∃ v, polygonalPoint s b w t = flagLinePoint s a v := by
  have h : 1 ≤ w.length := List.length_pos_iff.mpr hw
  simp only [polygonalPoint, ite_eq_right hw]
  generalize max 0 (min 1 t) * (w.length : ℝ) = u
  have hi : min ⌊u⌋₊ (w.length-1) < w.length := by omega
  rw [List.getElem?_eq_getElem hi, Option.getD_some]
  exact ⟨_, List.getElem_mem hi, _, rfl⟩

/-! The base edge of a Tutte triangle. -/
section
variable (M : Decorated (ST4.size n)) (q : TutteTriangle M)

abbrev bf : Flag (ST4.size n) := triangleFlag M q
abbrev bc : Fin 3 := cr (triangleFlag M q).2

theorem base_start : sideOrigin M (.inr q) = pt M (seam M (bf M q)) (triangleCorner (bc M q)) := rfl

theorem base_end : sideOrigin M (tutteFlip M (.inr q)) = pt M (bf M q) (triangleCorner (bc M q)) := by
  rw [← origin_end]; rfl

theorem base_mid : pt M (seam M (bf M q)) (triangleCorner 1) = pt M (bf M q) (triangleCorner 1) := by
  unfold seam; split_ifs <;> exact corner_eq M _ (by decide)

theorem base_index : (if (bf M q).1.1 ∈ M.2 then (2 : Fin 3) else 0) ≠ bc M q ∧
    (if (bf M q).1.1 ∈ M.2 then (2 : Fin 3) else 0) ≠ 1 := by
  have h := (first_iff M _).1 (P70.triangleFlag_first M q)
  unfold bc
  by_cases ho : (triangleFlag M q).1.1 ∈ M.2
  · rw [ite_eq_left ho, h.2 ho]; decide
  · have hb : (triangleFlag M q).2 = true := by
      cases hb : (triangleFlag M q).2
      · exact absurd (h.1 hb) ho
      · rfl
    rw [ite_eq_right ho, hb]; decide

theorem base_trace {t : Flag (ST4.size n)} (ht : t = bf M q ∨ t = seam M (bf M q)) {i j : Fin 3}
    (hi : i = bc M q ∨ i = 1) (hj : j = bc M q ∨ j = 1) (u : ℝ) :
    pt M t (lineTriangle (rc i) (rc j) u) ∈ tutteSideTrace M (.inr q) := by
  obtain ⟨h1, h2⟩ := base_index M q
  have hb : barycentric (lineTriangle (rc i) (rc j) u)
      (if (bf M q).1.1 ∈ M.2 then (2 : Fin 3) else 0) = 0 := by
    apply line_side
    · rcases hi with rfl | rfl <;> assumption
    · rcases hj with rfl | rfl <;> assumption
  rcases ht with rfl | rfl
  · exact Or.inl ⟨_, hb, rfl⟩
  · exact Or.inr ⟨_, hb, rfl⟩
end

/-- Along one base edge and back along another one with the same end. -/
theorem two_edges (q r : TutteTriangle (representative s.1))
    (h : sideOrigin _ (tutteFlip _ (.inr q)) = sideOrigin _ (tutteFlip _ (.inr r))) (b : Sphere) :
    ∃ w : PolygonalCode, w.Valid s ∧
      polygonalPoint s b w 0 = pl s (sideOrigin _ (.inr q)) ∧
      polygonalPoint s b w 1 = pl s (sideOrigin _ (.inr r)) ∧
      ∀ t, polygonalPoint s b w t ∈ pl s ''
        (tutteSideTrace _ (.inr q) ∪ tutteSideTrace _ (.inr r)) := by
  let M := representative s.1
  let w : PolygonalCode := [ln (seam M (bf M q)) (bc M q) 1, ln (bf M q) 1 (bc M q),
    ln (bf M r) (bc M r) 1, ln (seam M (bf M r)) 1 (bc M r)]
  have hw : w ≠ [] := by simp [w]
  refine ⟨w, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a ha
    simp only [w, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> exact ⟨flagNumber_lt _, rc_mem _, rc_mem _⟩
  · intro i hi
    have hi' : i < 3 := by
      have : i + 1 < 4 := hi
      omega
    interval_cases i
    · change flagLinePoint s (ln _ _ _) 1 = flagLinePoint s (ln _ _ _) 0
      rw [ln_one, ln_zero, base_mid]
    · change flagLinePoint s (ln _ _ _) 1 = flagLinePoint s (ln _ _ _) 0
      rw [ln_one, ln_zero, ← base_end, ← base_end, h]
    · change flagLinePoint s (ln _ _ _) 1 = flagLinePoint s (ln _ _ _) 0
      rw [ln_one, ln_zero, base_mid]
  · rw [poly_zero s hw]
    change flagLinePoint s (ln _ _ _) 0 = _
    rw [ln_zero, base_start]
  · rw [poly_one s hw]
    change flagLinePoint s (ln _ _ _) 1 = _
    rw [ln_one, base_start]
  · intro t
    obtain ⟨a, ha, v, hv⟩ := poly_mem s hw b t
    rw [hv]
    simp only [w, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> rw [ln_point] <;> refine mem_image_of_mem _ ?_
    · exact Or.inl (base_trace M q (.inr rfl) (.inl rfl) (.inr rfl) v)
    · exact Or.inl (base_trace M q (.inl rfl) (.inr rfl) (.inl rfl) v)
    · exact Or.inr (base_trace M r (.inl rfl) (.inl rfl) (.inr rfl) v)
    · exact Or.inr (base_trace M r (.inr rfl) (.inr rfl) (.inl rfl) v)

end CriticalFK.P1285
