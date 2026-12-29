import CriticalFK.P2243Defs
import CriticalFK.P2045Seen
import CriticalFK.P1856Squeeze

/-! P2243: the actual scene is `Closed` near a protected set up to a small mass, at any fixed fineness. A scene with fine tiles has a right list of places, so the hypothesis of
`Heads` on `Closed` can be used with the actual scene alone. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2243
open I01 P1856

/-- The actual scenes of a case leave no step out. -/
def Shuts (C : Case) : Prop := ∀ Z, IsCompact Z → C.Forces Z fun S _ => P2247.Closed S Z

/-- Two halves of a triangle have a common point. -/
theorem halves_near {S : Scene} {δ : ℝ} (hf : S.Fine δ) {i n : ℕ} {b b' : Bool} {o p : ST1.Sphere} (ho : o ∈ S.spot (i,n,b)) (hp : p ∈ S.spot (i,n,b')) : dist p o ≤ 2 * δ := by
  have base : ∃ t, S.flag (i,n,false) = some t := by
    cases h : S.flag (i,n,false) with
    | some t => exact ⟨t, rfl⟩
    | none =>
      have h1 : S.flag (i,n,b) = none := by
        unfold Scene.flag at h ⊢
        simp only [Bool.false_eq_true, ite_false, Option.map_eq_none_iff] at h ⊢
        exact h
      simp [Scene.spot, h1] at ho
  obtain ⟨t, ht⟩ := base
  have half : ∀ b, S.spot (i,n,b) = S.tile (if b then S03.seam S.map t else t) := by
    intro b
    have h1 : S.flag (i,n,b) = some (if b then S03.seam S.map t else t) := by
      unfold Scene.flag at ht ⊢
      simp only [Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at ht ⊢
      obtain ⟨u, hu, rfl⟩ := ht
      exact ⟨u, hu, rfl⟩
    simp [Scene.spot, h1]
  let v := S.real.placement (ST1.flagInclusion S.map.1.val t (ST1.triangleCorner 1))
  have hv : ∀ b, v ∈ S.spot (i,n,b) := by
    intro b
    rw [half]
    cases b with
    | false => exact mem_image_of_mem _ (mem_range_self _)
    | true =>
      refine ⟨ST1.flagInclusion S.map.1.val (S03.seam S.map t) (ST1.triangleCorner 1), mem_range_self _, ?_⟩
      exact congrArg S.real.placement (P2045.seam_corner_one t)
  have e1 : dist p v ≤ δ := by have h := hv b'; rw [half] at h hp; exact hf _ p hp v h
  have e2 : dist v o ≤ δ := by have h := hv b; rw [half] at h ho; exact hf _ v h o ho
  linarith [dist_triangle p v o]

/-- Finitely many places. -/
theorem places_finite (S : Scene) : {a : ℕ × ℕ | ∃ b, (S.spot (a.1,a.2,b)).Nonempty}.Finite := by
  have hsub : {a : ℕ × ℕ | ∃ b, (S.spot (a.1,a.2,b)).Nonempty} ⊆ ⋃ i ∈ Finset.range (S.code.groups.getD S.block.val []).length,
      (fun n => (i,n)) '' (Finset.range (((S.piece i).map fun p => (rawSides p).length).getD 0) : Set ℕ) := by
    rintro ⟨i, n⟩ ⟨b, o, ho⟩
    dsimp only at ho
    cases hp : S.piece i with
    | none => simp [Scene.spot, Scene.flag, hp] at ho
    | some p =>
      have hi : i < (S.code.groups.getD S.block.val []).length := by
        by_contra hn
        have : S.piece i = none := by unfold Scene.piece blockPiece; rw [List.getElem?_eq_none (not_lt.1 hn)]; rfl
        rw [this] at hp; cases hp
      have hn : n < (rawSides p).length := by
        by_contra hn
        simp [Scene.spot, Scene.flag, hp, List.getElem?_eq_none (not_lt.1 hn)] at ho
      refine mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi, n, ?_, rfl⟩
      simpa [hp] using hn
  exact ((Finset.finite_toSet _).biUnion fun i _ => (Finset.finite_toSet _).image _).subset hsub

/-- **A scene with fine tiles has a right list of places.** -/
theorem places_exist (S : Scene) {η : ℝ} (hη : 0 < η) (Z : Set ℂ) (hf : S.Fine (η / 8)) : ∃ Λ, S.Located η Z (fun _ _ => True) Λ := by
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show η / 2 < η by linarith)
  have key : ∀ a : ℕ × ℕ, (∃ b, S.Near Z (a.1,a.2,b)) → ∃ B : RationalBall, B.2.2 = r ∧ ∀ b, S.spot (a.1,a.2,b) ⊆ Metric.ball (rationalCenter B) r := by
    rintro ⟨i, n⟩ ⟨b, o, ho, -⟩
    obtain ⟨v, hv⟩ := P591.center_dense.exists_dist_lt o (show 0 < η / 4 by linarith)
    refine ⟨(v.1, v.2.1, r), rfl, fun b' p hp => ?_⟩
    have h1 := halves_near hf ho hp
    have h2 : dist o (rationalCenter (v.1, v.2.1, r)) < η / 4 := hv
    rw [Metric.mem_ball]
    linarith [dist_triangle p o (rationalCenter (v.1, v.2.1, r))]
  choose! B h1 h2 using key
  have hfin : {a : ℕ × ℕ | ∃ b, S.Near Z (a.1,a.2,b)}.Finite := (places_finite S).subset fun a ⟨b, h⟩ => ⟨b, h.left⟩
  refine ⟨hfin.toFinset.toList.map fun a => (a, B a), ?_, fun i n _ h => ⟨((i,n), B (i,n)), ?_, rfl, ?_⟩⟩
  · intro e he b
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
    have ha : ∃ b, S.Near Z (a.1,a.2,b) := by simpa using ha
    change S.spot (a.1,a.2,b) ⊆ Metric.ball (rationalCenter (B a)) (((B a).2.2 : ℚ) : ℝ)
    rw [h1 a ha]
    exact h2 a ha b
  · exact List.mem_map.2 ⟨(i,n), by simpa using h, rfl⟩
  · change (((B (i,n)).2.2 : ℚ) : ℝ) ≤ η
    rw [h1 (i,n) h]
    exact hr2.le

/-- **The actual scene is `Closed`, for large sizes.** -/
theorem closed_secure {C : Case} (hs : C.Settles) (hc : Shuts C) {Z : Set ℂ} (hZ : IsCompact Z) (bound : ℕ) :
    C.Secure bound (C.Protects Z) fun j => {s | ¬ P2247.Closed (C.scene j s) Z} := by
  intro ε hε
  have h2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  obtain ⟨η, hη, H⟩ := hc Z hZ bound _ h2
  obtain ⟨A, O, hA, hO, a1, a2⟩ := hs Z hZ (η / 8) (by linarith) bound _ h2
  refine ⟨A, O, hA, hO, a1.trans ENNReal.half_le_self, ?_⟩
  filter_upwards [a2, H] with j b1 b2
  refine (measure_mono (?_ : (_ : Set (C.Ω × MosaicMarks)) ⊆ _ ∪ _)).trans ((measure_union_le _ _).trans ((add_le_add b1 b2).trans (ENNReal.add_halves ε).le))
  rintro s ⟨g1, g2⟩
  by_cases g : s ∈ C.Protects Z ∧ (C.scene j s).Fit ∧ (C.scene j s).Fine (η / 8) ∧ (C.scene j s).Covers Z
  · obtain ⟨g3, g4, g5, g6⟩ := g
    obtain ⟨Λ, hΛ⟩ := places_exist _ hη Z g5
    have c : (C.scene j s).Certified η Z Λ (C.scene j s).data := ⟨g4, rfl, fun t p hp q hq => (g5 t p hp q hq).trans (by linarith), g6, hΛ⟩
    exact Or.inr ⟨g3, Λ, C.scene j s, c, c, g2⟩
  · exact Or.inl ⟨g1, g⟩

end CriticalFK.P2243
