import CriticalFK.P493SelectionBounds

/-! A path-selected hole and the exceptional set for its diameter. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
open S48 S07
variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}

def selectedIndex (m : ℕ) (ε : ℝ) (v : CornerPath) : ℕ := (smallPick m ε v).getD 0

def selectedHole (T : TreeSpace Ω) (m : ℕ) (ε : ℝ) (ω : Ω) : Set ℂ :=
  T.map ω (selectedIndex m ε (T.path ω)) '' Metric.closedBall 0 1

theorem measurable_selectedIndex (m : ℕ) (ε : ℝ) : Measurable (selectedIndex m ε) :=
  (measurable_of_countable (fun j : Option ℕ => j.getD 0)).comp (measurable_smallPick m ε)

theorem selectedIndex_eq {m : ℕ} {ε : ℝ} {v : CornerPath} {j : ℕ}
    (h : smallPick m ε v = some j) : selectedIndex m ε v = j := by
  simp [selectedIndex, h]

theorem selectedHole_bad_ae (h1 : L5_1) (hT : IsDiskTree T)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    {ω | ¬ (selectedHole T m ε ω ⊆ Metric.closedBall 0 1 ∧
      Metric.diam (selectedHole T m ε ω) < ε)} =ᵐ[T.law] largeSelected T m ε := by
  filter_upwards [ae_tree_smallPick h1 hT m hε, hT.2.2.2.2.2.2.2] with ω hω hg
  obtain ⟨j, hj, -, -, -⟩ := hω
  have hi := hg.2.2.2.2.2.2.2.2.1 j (smallPick_valid m ε _ j hj)
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hi
  have hs := piece_closed_image_subset (hg.2.2.2.2.2.2.2.2.2.1 j c hc)
  apply propext
  simp only [mem_setOf_eq, selectedHole, selectedIndex_eq hj, hs, true_and,
    not_lt, largeSelected, hj, Option.some.injEq]
  constructor
  · intro h
    exact ⟨j, rfl, h⟩
  · rintro ⟨i, rfl, h⟩
    exact h

theorem selectedHole_bad_nullMeasurable (h1 : L5_1) (hT : IsDiskTree T)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    NullMeasurableSet {ω | ¬ (selectedHole T m ε ω ⊆ Metric.closedBall 0 1 ∧
      Metric.diam (selectedHole T m ε ω) < ε)} T.law :=
  (measurableSet_largeSelected hT m ε).nullMeasurableSet.congr
    (selectedHole_bad_ae h1 hT m hε).symm

theorem selectedHole_bad_measure (h1 : L5_1) (hT : IsDiskTree T)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    T.law {ω | ¬ (selectedHole T m ε ω ⊆ Metric.closedBall 0 1 ∧
      Metric.diam (selectedHole T m ε ω) < ε)} = T.law (largeSelected T m ε) :=
  measure_congr (selectedHole_bad_ae h1 hT m hε)

theorem open_selectedHole_hull (h1 : L5_1) (hT : IsDiskTree T)
    {O : OpenStep Ω} {d : ℕ} {k : ℕ → ℕ} (m : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hO : O.Valid T d (smallPick m ε) k) :
    ∃ U : Set (O.Out × Ω), MeasurableSet U ∧
      (O.law.prod T.law) U = T.law (largeSelected T m ε) ∧
      ∀ z, z ∉ U → selectedHole T m ε (O.tree z.1 z.2) ⊆ Metric.closedBall 0 1 ∧
        Metric.diam (selectedHole T m ε (O.tree z.1 z.2)) < ε := by
  let B := {ω | ¬ (selectedHole T m ε ω ⊆ Metric.closedBall 0 1 ∧
    Metric.diam (selectedHole T m ε ω) < ε)}
  have hB := selectedHole_bad_nullMeasurable h1 hT m hε
  have hq : Measure.QuasiMeasurePreserving (Function.uncurry O.tree)
      (O.law.prod T.law) T.law := ⟨hO.2.2.2.2.1, by rw [hO.2.2.2.2.2.2.1]⟩
  let A := Function.uncurry O.tree ⁻¹' B
  refine ⟨toMeasurable (O.law.prod T.law) A, measurableSet_toMeasurable _ _, ?_, ?_⟩
  · rw [measure_toMeasurable]
    calc
      (O.law.prod T.law) A = ((O.law.prod T.law).map (Function.uncurry O.tree)) B :=
        (Measure.map_apply₀ hO.2.2.2.2.1.aemeasurable (by
          rw [hO.2.2.2.2.2.2.1]; exact hB)).symm
      _ = T.law B := by rw [hO.2.2.2.2.2.2.1]
      _ = T.law (largeSelected T m ε) := selectedHole_bad_measure h1 hT m hε
  · intro z hz
    by_contra hh
    exact hz (subset_toMeasurable _ _ hh)

#print axioms selectedHole_bad_measure
#print axioms open_selectedHole_hull
end CriticalFK.P493
