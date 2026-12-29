import CriticalFK.P578Assemble

/-! `P578.GainReading` is false for regular records whose two chunks are EQUAL: the clause
`if g = x` of `I01.RegularRecord` gives both the anchor `-seamFar`, and no reading has this.
The repaired text asks for `X ≠ Y`; the records which are left out have reference mass zero. -/
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P1503
open CriticalFK.I01 CriticalFK.P578

/-- `P578.GainReading` with the additional hypothesis `X ≠ Y`. -/
def GainReading : Prop := ∀ (e : PassageCase) (d : ℕ), e.Valid d → e.kind = .positive →
  ∃ r₀ : ℝ, ∀ r ≥ r₀, let P := unitPerimeter r
    ∀ R X Y, RegularRecord e r P R → PlainRecord R → R.seam = some (X,Y) → X ≠ Y →
    ∀ A₀ A₁ Gm Gp Z runs J,
      let A := A₀ ++ (ringStep (sideOf e.half.coordinate) runs, J) :: A₁
      let m := ringIndex e r R (wsum A₁ e.half.coordinate) runs.length
      let at' := fun i => ((runs.take i).sum : ℤ)
      Windows e r P R A Gm Gp Z → Stays A₀ ((slack e : ℝ) * P) → Stays A₁ ((slack e : ℝ) * P) →
      Stays Z ((slack e : ℝ) * P) → RingFits e P X.runs Y.runs runs m → J.1 = runs.sum →
      Wide e P (mainWord R A Gm Gp Z) ∧
      ∀ y, MainSeen e r P y (mainWord R A Gm Gp Z) → y.offspring e r = J ∧
        (InnerSeen e r P R (runs.sum - at' m) (at' m - at' (m - seamNear e P))
          (at' (m + seamNear e P) - at' m) J y.source y.innerTarget y.innerCoins →
          Shows e r P R y)

/-- No sample shows a record with two equal chunks. -/
theorem shows_ne {e : PassageCase} {r P : ℝ} {R : PassageRecord} {y : TargetedSample}
    (hk : e.kind = .positive) (hv : 0 < seamNear e P) (h : Shows e r P R y) {X Y : S20.SeamChunk}
    (hs : R.seam = some (X,Y)) : X ≠ Y := by
  rintro rfl
  rw [← h.2] at hs
  simp only [passageRecord, ite_eq_left hk, Option.some.injEq, Prod.mk.injEq] at hs
  have := congrArg S20.SeamChunk.outerAnchor (hs.1.trans hs.2.symm)
  simp only [seamChunk] at this
  omega

/-- A regular record with two different chunks has the two right anchors. -/
theorem seam_anchors {e : PassageCase} {r P : ℝ} {R : PassageRecord} (hR : RegularRecord e r P R)
    (hk : e.kind = .positive) {X Y : S20.SeamChunk} (hs : R.seam = some (X,Y)) (hne : X ≠ Y) :
    X = seamChunk X.runs 0 (chunkLength e P) (-(seamFar e P : ℤ)) ∧
    Y = seamChunk Y.runs 0 (chunkLength e P) (seamNear e P) ∧
    X.runs.length = chunkLength e P ∧ Y.runs.length = chunkLength e P := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,h,-⟩ := hR
  rw [ite_eq_left hk] at h
  obtain ⟨x,y,hxy,hg⟩ := h
  rw [hs] at hxy
  obtain ⟨rfl,rfl⟩ := Prod.ext_iff.1 (Option.some.inj hxy)
  have h1 := hg X (by simp)
  have h2 := hg Y (by simp)
  rw [ite_eq_left rfl] at h1
  rw [ite_eq_right (Ne.symm hne)] at h2
  exact ⟨h1.1, h2.1, h1.2.1, h2.2.1⟩

/-- The records which are left out have reference mass zero. -/
theorem reference_eq {e : PassageCase} {r P : ℝ} (hk : e.kind = .positive)
    (hv : 0 < seamNear e P) {R : PassageRecord} {X : S20.SeamChunk} (hs : R.seam = some (X,X)) :
    referenceRecord e r P {R} = 0 := by
  have hB := blocks_probability e r P
  have hO := offsets_probability e r P
  unfold referenceRecord
  dsimp only
  have hseam : (referenceFactors e r P).seam {R.seam} = 0 := by
    simp only [referenceFactors, ite_eq_left hk, hs]
    rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
    refine measure_mono_null (t := {X} ×ˢ {X}) ?_ ?_
    · rintro ⟨x,y⟩ hxy
      rw [mem_preimage, mem_singleton_iff] at hxy
      exact Prod.ext_iff.1 (Option.some.inj hxy)
    · rw [Measure.prod_prod]
      by_cases ha : X.outerAnchor = seamNear e P
      · have : chunkLaw (seamFar e P - seamNear e P + 1) (-(seamFar e P : ℤ)) {X} = 0 := by
          unfold chunkLaw
          rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
          refine measure_mono_null (t := ∅) ?_ measure_empty
          intro x hx
          rw [mem_preimage, mem_singleton_iff] at hx
          have := congrArg S20.SeamChunk.outerAnchor hx
          simp only at this
          omega
        rw [this, zero_mul]
      · have : chunkLaw (seamFar e P - seamNear e P + 1) (seamNear e P) {X} = 0 := by
          unfold chunkLaw
          rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
          refine measure_mono_null (t := ∅) ?_ measure_empty
          intro x hx
          rw [mem_preimage, mem_singleton_iff] at hx
          exact ha (congrArg S20.SeamChunk.outerAnchor hx).symm
        rw [this, mul_zero]
  have hT : IsProbabilityMeasure (referenceFactors e r P).tags := by
    simp only [referenceFactors]; infer_instance
  have hS : IsProbabilityMeasure (referenceFactors e r P).seam := by
    simp only [referenceFactors, ite_eq_left hk]
    constructor
    rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, preimage_univ,
      measure_univ]
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  refine measure_mono_null (t := univ ×ˢ ({R.seam} ×ˢ univ)) ?_ ?_
  · rintro ⟨⟨w,x⟩,s,t⟩ hz
    rw [mem_preimage, mem_singleton_iff] at hz
    subst hz
    exact ⟨trivial, rfl, trivial⟩
  · rw [Measure.prod_prod, Measure.prod_prod, hseam]; simp

end CriticalFK.P1503
