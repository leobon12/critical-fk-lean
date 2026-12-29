import CriticalFK.I01DefsSurface

/-! K15 (moved from P534Repair): the two records of `I01.HasUnitCompanion` have the same null sets. The clause itself
stands in `I01DefsSurface` since K47. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P534
open I01

/-- What is read of a map without central loop: the sphere, and the profiles of all tests in the three charts. -/
def sphereRecord {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω) (T : ℕ → ℝ) (ω : Ω) : S09.SphereSample × (ReadChart → SurfaceProfiles) :=
  (x.limit ω, fun g => spatialProfiles g x T ω)

/-- The same for the companion. -/
def companionRecord {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (T : CostUnits) (ω : Ω) : S09.SphereSample × (ReadChart → SurfaceProfiles) :=
  ((y.sphere ω).1, fun g => surfaceProfiles g y T ω)

/-- What the present users need: the two records have the same null sets. `P1384Main` uses the first half, `P556Exact` the second one. -/
theorem repaired_null {Ω : Type} [MeasurableSpace Ω] {x : SpatialData Ω} {T : ℕ → ℝ} (hm : Measurable (sphereRecord x T)) (h : HasUnitCompanion x T) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (y : RawSurfaceData Ω'), IsUnitChartExtraction x.index y ∧ HasSurfaceLimits y (sizeUnits T x.index) ∧
      y.primary.law.map (companionRecord y (sizeUnits T x.index)) ≪ x.law.map (sphereRecord x T) ∧
      x.law.map (sphereRecord x T) ≪ y.primary.law.map (companionRecord y (sizeUnits T x.index)) := by
  obtain ⟨E, m, y, c, c', w, h1, h2, hc, hc', hw, h0, h⟩ := h
  let _ := m
  refine ⟨E, m, y, h1, h2, ?_⟩
  have ho : Measurable fun r : (S09.SphereSample × Bool) × (ReadChart → SurfaceProfiles) => (r.1.1, r.2) := measurable_fst.fst.prodMk measurable_snd
  have my : Measurable fun ω => (((y.sphere ω).1, c' (y.sphere ω)), fun g => surfaceProfiles g y (sizeUnits T x.index) ω) :=
    (h1.2.2.1.fst.prodMk (hc'.comp h1.2.2.1)).prodMk (measurable_pi_iff.2 fun g => (h2 g).2.1)
  have mx : Measurable fun ω => ((x.limit ω, c ω), fun g => spatialProfiles g x T ω) := (hm.fst.prodMk hc).prodMk hm.snd
  have mw : Measurable fun r : (S09.SphereSample × Bool) × (ReadChart → SurfaceProfiles) => w r.1 := hw.comp measurable_fst
  have ex : x.law.map (sphereRecord x T) = (x.law.map fun ω => ((x.limit ω, c ω), fun g => spatialProfiles g x T ω)).map fun r => (r.1.1, r.2) :=
    (Measure.map_map ho mx).symm
  have ey : y.primary.law.map (companionRecord y (sizeUnits T x.index)) =
      (y.primary.law.map fun ω => (((y.sphere ω).1, c' (y.sphere ω)), fun g => surfaceProfiles g y (sizeUnits T x.index) ω)).map fun r => (r.1.1, r.2) :=
    (Measure.map_map ho my).symm
  rw [ex, ey, h]
  refine ⟨(withDensity_absolutelyContinuous _ _).map ho, (withDensity_absolutelyContinuous' mw.aemeasurable ?_).map ho⟩
  exact (ae_map_iff mx.aemeasurable (mw (measurableSet_singleton 0)).compl).2 (h0.mono fun _ h => h.1)

end CriticalFK.P534
#print axioms CriticalFK.P534.repaired_null
