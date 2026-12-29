import CriticalFK.P493Select
import CriticalFK.P493Diameter
import CriticalFK.P493Probability

/-! A selector with a positive deterministic size floor and a small spatial image. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
open S48 S07
variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}

theorem tree_path_law (hT : IsDiskTree T) : T.law.map T.path = uniformSplitLaw 1 := by
  haveI : IsProbabilityMeasure T.law := hT.1
  have hm : Measurable fun ω => (T.path ω, fun j => T.shift j ω) :=
    hT.2.2.1.prodMk (Measurable.of_eval hT.2.2.2.1)
  have he := congrArg (Measure.map (Prod.fst : CornerPath × (ℕ → Ω) → CornerPath))
    hT.2.2.2.2.2.2.1
  rw [Measure.map_map measurable_fst hm] at he
  simpa only [Function.comp_def, Measure.map_fst_prod, measure_univ, one_smul] using he

theorem ae_tree_smallPick (h1 : S07.L5_1) (hT : IsDiskTree T)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂T.law, ∃ j, smallPick m ε (T.path ω) = some j ∧ m ≤ j ∧
      0 < jumpSize (T.path ω) j ∧ jumpSize (T.path ω) j < ε := by
  apply ae_of_ae_map (μ := T.law) (p := fun v => ∃ j, smallPick m ε v = some j ∧
    m ≤ j ∧ 0 < jumpSize v j ∧ jumpSize v j < ε) hT.2.2.1.aemeasurable
  rw [tree_path_law hT]
  exact ae_smallPick h1 m hε

def largeSelected (T : TreeSpace Ω) (m : ℕ) (ε : ℝ) : Set Ω :=
  {ω | ∃ j, smallPick m ε (T.path ω) = some j ∧
    ε ≤ Metric.diam (T.map ω j '' Metric.closedBall 0 1)}

theorem measurableSet_largeSelected (hT : IsDiskTree T) (m : ℕ) (ε : ℝ) :
    MeasurableSet (largeSelected T m ε) := by
  unfold largeSelected
  simp only [ofPred_exists, ofPred_and]
  exact MeasurableSet.iUnion fun j =>
    (((measurable_smallPick m ε).comp hT.2.2.1) (measurableSet_singleton (some j))).inter
      (measurableSet_le measurable_const (measurable_piece_diameter hT j))

theorem eventually_small_selected (hT : IsDiskTree T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂T.law, ∀ᶠ m in atTop, ω ∉ largeSelected T m ε := by
  filter_upwards [hT.2.2.2.2.2.2.2] with ω hω
  filter_upwards [eventually_small_piece hω hε] with m hm
  rintro ⟨j, hj, hd⟩
  have hi := ((smallPick_some_iff m ε _ j).1 hj).1.1
  have hp := hω.2.2.2.2.2.2.2.2.1 j (smallPick_valid m ε _ j hj)
  exact (hm j hi hp).not_ge hd

theorem selection_bounds (h1 : S07.L5_1) (hT : IsDiskTree T)
    {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ m : ℕ, ∃ c > 0,
      T.law {ω | selectedSize (T.path ω) (smallPick m ε (T.path ω)) < c} < η ∧
      T.law (largeSelected T m ε) < η ∧
      ∀ᵐ ω ∂T.law, ∃ j, smallPick m ε (T.path ω) = some j ∧
        0 < jumpSize (T.path ω) j ∧ jumpSize (T.path ω) j < ε ∧
        T.map ω j '' Metric.closedBall 0 1 ⊆ Metric.closedBall 0 1 := by
  haveI : IsProbabilityMeasure T.law := hT.1
  obtain ⟨m, hm⟩ := exists_event_probability_lt T.law (fun m => largeSelected T m ε)
    (fun m => (measurableSet_largeSelected hT m ε).nullMeasurableSet)
    (eventually_small_selected hT hε) hη
  have ha := ae_tree_smallPick h1 hT m hε
  obtain ⟨c, hc, hcp⟩ := exists_positive_floor T.law
    (measurable_selectedSize hT.2.2.1 ((measurable_smallPick m ε).comp hT.2.2.1))
    (by
      filter_upwards [ha] with ω hω
      obtain ⟨j, hj, -, hp, -⟩ := hω
      simpa only [Function.comp_def, hj, selectedSize_some] using hp) hη
  refine ⟨m, c, hc, hcp, hm, ?_⟩
  filter_upwards [ha, hT.2.2.2.2.2.2.2] with ω hω hg
  obtain ⟨j, hj, -, hp, hs⟩ := hω
  have hi := hg.2.2.2.2.2.2.2.2.1 j (smallPick_valid m ε _ j hj)
  obtain ⟨c, hpiece⟩ := Option.isSome_iff_exists.1 hi
  exact ⟨j, hj, hp, hs, piece_closed_image_subset (hg.2.2.2.2.2.2.2.2.2.1 j c hpiece)⟩

#print axioms selection_bounds
end CriticalFK.P493
