import CriticalFK.P227NearReadout
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.BorelCantelli

/-! An iid pool meets, near almost every point of a set C, the set C itself.
With `near_readout` a refinement of the tests adds no exterior record. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P227
open S11

/-- An iid sequence meets every set of positive measure. -/
theorem pool_meets {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    {B : Set E} (hB : MeasurableSet B) (h0 : μ B ≠ 0) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => μ), ∃ n, x n ∈ B := by
  have hlt : μ Bᶜ < 1 := by
    rw [prob_compl_eq_one_sub hB]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h0
  rw [ae_iff]
  have hsub : ∀ n : ℕ, Measure.infinitePi (fun _ : ℕ => μ) {x | ¬ ∃ n, x n ∈ B} ≤
      (μ Bᶜ) ^ n := by
    intro n
    calc _ ≤ Measure.infinitePi (fun _ : ℕ => μ)
          (Set.pi (Finset.range n : Set ℕ) fun _ => Bᶜ) :=
          measure_mono fun x (hx : ¬ ∃ n, x n ∈ B) i _ hi => hx ⟨i, hi⟩
      _ = (μ Bᶜ) ^ n := by
          rw [Measure.infinitePi_pi _ (fun _ _ => hB.compl)]
          simp
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) hsub)
    zero_le

/-- Almost every point of C is a point of C near which C has positive measure. -/
theorem ae_dense_point {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E) (C : Set E) :
    ∀ᵐ y ∂μ, y ∈ C → ∀ O ∈ TopologicalSpace.countableBasis E, y ∈ O → μ (O ∩ C) ≠ 0 := by
  have : ∀ O ∈ TopologicalSpace.countableBasis E, ∀ᵐ y ∂μ, y ∈ C → y ∈ O → μ (O ∩ C) ≠ 0 := by
    intro O _
    by_cases h : μ (O ∩ C) = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with y hy hC hO
      exact absurd ⟨hO, hC⟩ hy
    · exact Eventually.of_forall fun y _ _ => h
  filter_upwards [(ae_ball_iff (TopologicalSpace.countable_countableBasis E)).2 this]
    with y hy hC O hO hyO
  exact hy O hO hC hyO

/-- One almost sure event for the pool: all basic open sets at once. -/
theorem pool_dense_in {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    {C : Set E} (hC : MeasurableSet C) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => μ), ∀ O ∈ TopologicalSpace.countableBasis E,
      μ (O ∩ C) ≠ 0 → ∃ n, x n ∈ O ∩ C := by
  refine (ae_ball_iff (TopologicalSpace.countable_countableBasis E)).2 fun O hO => ?_
  by_cases h : μ (O ∩ C) = 0
  · exact Eventually.of_forall fun x h' => absurd h h'
  · filter_upwards [pool_meets μ (((TopologicalSpace.isBasis_countableBasis E).isOpen
      hO).measurableSet.inter hC) h] with x hx _
    exact hx

/-- The records of the targets outside the window, for one list of tests. -/
def exteriorRecords (F : SphereMap) (x : ℂ) (y : ℕ → ℂ) (p : ℕ → Curve) (K : Set Sph)
    (V : Window) (A : List DirectedPortion) : Set (List (DirectedRecord Sph)) :=
  {r | ∃ j, F (pt (y j)) ∉ onSphere V ∧
    r = anchoredReadout K V (F '' disc) (F ∘ discChord x (y j)) A ((p j).map F)}

/-- **A refinement of the tests adds no exterior record.** The old tests are a
part of the new ones and dense among the exterior targets. -/
theorem exteriorRecords_refine {F : SphereMap} (hF : CallerMap F) {x : ℂ} {y o : ℕ → ℂ}
    {p po : ℕ → Curve} (h : DiskFan x y p)
    (hsub : ∀ k, ∃ j, y j = o k ∧ p j = po k) (K : Set Sph) (V : Window)
    (A : List DirectedPortion) (hA : ∀ a ∈ A, markerPoint a ∈ F '' disc)
    (hd : ∀ j, F (pt (y j)) ∉ onSphere V → ∀ O ∈ 𝓝 (y j),
      ∃ k, o k ∈ O ∧ F (pt (o k)) ∉ onSphere V) :
    exteriorRecords F x o po K V A = exteriorRecords F x y p K V A := by
  ext r
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨j, hj, hp⟩ := hsub k
    exact ⟨j, by rw [hj]; exact hk, by rw [hj, hp]⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨k, hkO, hkV⟩ := hd j hj _ (near_readout hF h K V A hA j hj)
    obtain ⟨l, hl, hp⟩ := hsub k
    refine ⟨k, hkV, ?_⟩
    have := hkO l hl (by rw [hl]; exact hkV)
    rw [this, hl, hp]

/-- An interior arc which some new test uses is used by an old one. -/
theorem uses_refine {x : ℂ} {y o : ℕ → ℂ} {p po : ℕ → Curve} (h : DiskFan x y p)
    (hsub : ∀ k, ∃ j, y j = o k ∧ p j = po k)
    (hd : ∀ j, ∀ O ∈ 𝓝 (y j), ∃ k, o k ∈ O) {a : Curve} (ha : a.finish ∈ disc) :
    (∃ k, UsesAnchor (po k) a) ↔ ∃ j, UsesAnchor (p j) a := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨j, -, hp⟩ := hsub k
    exact ⟨j, hp ▸ hk⟩
  · rintro ⟨j, s, t, hs, hst, ht, he⟩
    obtain ⟨O, hO, hu⟩ := near_target_uses h.facts j hs hst ht he ha
    rw [h.finish j] at hO
    obtain ⟨k, hk⟩ := hd j _ (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hO)
    obtain ⟨l, hl, hp⟩ := hsub k
    exact ⟨k, hp ▸ hu l (by rw [h.finish l, hl]; exact hk)⟩

end CriticalFK.P227
#print axioms CriticalFK.P227.exteriorRecords_refine
#print axioms CriticalFK.P227.uses_refine
#print axioms CriticalFK.P227.pool_dense_in
