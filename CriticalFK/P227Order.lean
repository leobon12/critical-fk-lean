import CriticalFK.S11StatementsTargets

noncomputable section
open Set MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P227
open S11

/-- Target ranks do not enter the path reader. -/
theorem fanPortion_eq_of_source_eq (d : DepthReader) (b : ComparisonBase)
    (e f : EndpointArray) (s n : ℕ) (h : (e s n).1 = (f s n).1) :
    fanPortion d (b, e) s n = fanPortion d (b, f) s n := by
  funext y
  simp only [fanPortion, h]

/-- The three target-indexed fields are independent of the test list. -/
theorem targetReadout_source (d : DepthReader) (b : ComparisonBase)
    (e f : EndpointArray) (s n : ℕ) (K : Set Sph) (V U : Window)
    (anchors : List DirectedPortion) (h : (e s n).1 = (f s n).1) :
    (targetReadout d (b, e) s n K V U anchors).portions =
        (targetReadout d (b, f) s n K V U anchors).portions ∧
    (targetReadout d (b, e) s n K V U anchors).commonPrefix =
        (targetReadout d (b, f) s n K V U anchors).commonPrefix ∧
    (targetReadout d (b, e) s n K V U anchors).branchGrouping =
        (targetReadout d (b, f) s n K V U anchors).branchGrouping := by
  have hp := fanPortion_eq_of_source_eq d b e f s n h
  simp only [targetReadout, hp, callerRegion, callerChart, h, and_self]

/-- Exterior records use the set of physical test targets, not their ranks. -/
theorem exteriorPortions_eq_of_range_eq (d : DepthReader) (b : ComparisonBase)
    (e f : EndpointArray) (s n : ℕ) (K : Set Sph) (V U : Window)
    (anchors : List DirectedPortion) (hs : (e s n).1 = (f s n).1)
    (ht : range (targetPoint (b, e) s n) = range (targetPoint (b, f) s n)) :
    (targetReadout d (b, e) s n K V U anchors).exteriorPortions =
      (targetReadout d (b, f) s n K V U anchors).exteriorPortions := by
  have hp := fanPortion_eq_of_source_eq d b e f s n hs
  ext r
  change (∃ j, targetPoint (b, e) s n j ∉ onSphere V ∧ _) ↔
    (∃ j, targetPoint (b, f) s n j ∉ onSphere V ∧ _)
  constructor
  · rintro ⟨j, hj, hr⟩
    obtain ⟨k, hk⟩ := ht ▸ (mem_range_self j : targetPoint (b, e) s n j ∈ _)
    exact ⟨k, by simpa only [hk] using hj,
      by simpa only [hk, hp, callerRegion, callerChart, hs] using hr⟩
  · rintro ⟨j, hj, hr⟩
    obtain ⟨k, hk⟩ := ht.symm ▸ (mem_range_self j : targetPoint (b, f) s n j ∈ _)
    exact ⟨k, by simpa only [hk] using hj,
      by simpa only [hk, hp, callerRegion, callerChart, hs] using hr⟩

/-- P6.14's stated order clause is a deterministic reindexing identity. -/
theorem P6_14_order_of : CriticalFK.S11.P6_14_order := by
  intro d K V U w e
  dsimp only
  intro s n anchors
  let f : EndpointArray := fun s n => ((w.2 s n).1, (w.2 s n).2 ∘ e s n)
  have h := targetReadout_source d w.1 w.2 f s n (pt '' K) V U anchors rfl
  refine ⟨h.1, h.2.1, ?_, h.2.2⟩
  apply exteriorPortions_eq_of_range_eq d w.1 w.2 f s n (pt '' K) V U anchors rfl
  ext y
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨(e s n).symm j, ?_⟩
    simp [targetPoint, f]
  · rintro ⟨j, rfl⟩
    exact ⟨e s n j, rfl⟩

end CriticalFK.P227
