import CriticalFK.P38MeshBound
import CriticalFK.P38RoundDisks
import CriticalFK.P38CollectionEvents

/-! The canonical disk law and its actual samples, after the mesh estimate.
The integer-radius family here is the family in the definition of the
whole-plane limit; no convergence is asserted by its definition. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open ST3

theorem s43_ae_branchesShrink (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), BranchesShrink U c k :=
  (s43_ae_branchesShrink_iff_level_prob h hU c).2
    fun _ hε => s43_tendsto_largeLevel_probability h hU c hε

theorem s43_ae_nestingGeometry (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), NestingGeometry U c k :=
  s43_ae_nestingGeometry_of_inside_shrink h hU c
    (ae_childClosureInside h.1 hU c) (s43_ae_branchesShrink h hU c)

theorem s43_ae_nestingCollectionReader (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c),
      S43.IsNestedReadout U c k (nestingCollectionReader U c k) ∧
      (nestingCollectionReader U c k).IsSimpleDisjoint :=
  s43_ae_reader_of_geometry h hU c (s43_ae_nestingGeometry h hU c)

theorem s43DiskLaw_spec (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) :
    S43.IsNestedCLE4In (onSphere U) (s43DiskLaw h U hU) :=
  s43DiskLaw_spec_of_geometry h hU (s43_ae_nestingGeometry h hU 0)

theorem occurrence_nonempty_iff (Γ : LoopCollection) :
    Nonempty (Occurrence Γ) ↔ Γ ≠ emptyCollection := by
  constructor
  · rintro ⟨i⟩ rfl
    exact Nat.not_lt_zero _ i.property
  · intro h
    by_contra hn
    apply h
    have hz : Γ.multiplicity = fun _ => 0 := by
      funext a
      by_contra ha
      exact hn ⟨⟨(a, 0), Nat.pos_of_ne_zero ha⟩⟩
    cases Γ
    simp_all only [emptyCollection]

theorem measurableSet_occurrence_nonempty :
    MeasurableSet {Γ : LoopCollection | Nonempty (Occurrence Γ)} := by
  simp_rw [occurrence_nonempty_iff]
  exact (measurableSet_singleton emptyCollection).compl

theorem s43_ae_reader_infinite (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c),
      Infinite (Occurrence (nestingCollectionReader U c k)) := by
  filter_upwards [s43_ae_nestingCollectionReader h hU c,
    ae_nested_readout_infinite h.1 hU c] with k hk hi
  exact hi _ (s43_readout_iff.1 hk.1).1

theorem s43DiskLaw_nonempty (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) :
    ∀ᵐ Γ ∂(s43DiskLaw h U hU : Measure LoopCollection),
      Nonempty (Occurrence Γ) := by
  change ∀ᵐ Γ ∂(gffLaw U (fun _ => 0)).map (nestingCollectionReader U 0), _
  apply (ae_map_iff (measurable_nestingCollectionReader_at h.1 hU.2 0).aemeasurable
    measurableSet_occurrence_nonempty).2
  filter_upwards [s43_ae_reader_infinite h hU 0] with k hk
  exact Infinite.nonempty _

theorem s43DiskLaw_simpleDisjoint (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) :
    ∀ᵐ Γ ∂(s43DiskLaw h U hU : Measure LoopCollection), Γ.IsSimpleDisjoint := by
  have hm := measurable_nestingCollectionReader_at h.1 hU.2 0
  have hn := (null_simpleDisjoint
    (s43DiskLaw h U hU : Measure LoopCollection) inferInstance).compl
  change (gffLaw U (fun _ => 0)).map (nestingCollectionReader U 0)
    {Γ | Γ.IsSimpleDisjoint}ᶜ = 0
  rw [Measure.map_apply₀ hm.aemeasurable hn]
  exact ae_iff.1 ((s43_ae_nestingCollectionReader h hU 0).mono fun _ hk => hk.2)

def s43ExhaustionLaw (h : S43.U6_1a) (n : ℕ) : ProbabilityMeasure LoopCollection :=
  s43DiskLaw h (roundWindow ((n : ℝ) + 1)) (roundWindow_boundedDisk (by positivity))

theorem s43ExhaustionLaw_spec (h : S43.U6_1a) (n : ℕ) :
    S43.IsNestedCLE4In (S43.disk ((n : ℝ) + 1)) (s43ExhaustionLaw h n) :=
  s43DiskLaw_spec h (roundWindow_boundedDisk (by positivity))

theorem s43_wholePlane_iff_exhaustion (h : S43.U6_1a)
    (ν : ProbabilityMeasure LoopCollection) :
    S43.IsWholePlaneNestedCLE4 ν ↔ Tendsto (s43ExhaustionLaw h) atTop (𝓝 ν) := by
  constructor
  · rintro ⟨νR, hνR, ht⟩
    have he : νR = s43ExhaustionLaw h := funext fun n =>
      s43_disk_law_unique (hνR n) (s43ExhaustionLaw_spec h n)
    rwa [he] at ht
  · intro ht
    exact ⟨s43ExhaustionLaw h, s43ExhaustionLaw_spec h, ht⟩

#print axioms s43DiskLaw_spec
#print axioms s43DiskLaw_nonempty
#print axioms s43DiskLaw_simpleDisjoint
#print axioms s43_wholePlane_iff_exhaustion

end CriticalFK.P38
