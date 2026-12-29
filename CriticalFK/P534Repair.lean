import CriticalFK.P534Assembly
import CriticalFK.K15Companion

/-! P534: the clause on the companion with a central loop, in which the density may read one bit besides the sphere, the colour of the marked side.
Since K47 this is the text of `I01.HasUnitCompanion` itself; the names of the repair stay as other names for it. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P534
open I01

/-- The repaired clause is the present one. -/
abbrev HasUnitCompanionR {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω) (T : ℕ → ℝ) : Prop := HasUnitCompanion x T

/-- The text before K47: the density reads the sphere only. -/
def HasSphereCompanion {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω) (T : ℕ → ℝ) : Prop :=
  ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (y : RawSurfaceData Ω') (w : S09.SphereSample → ℝ≥0∞),
    IsUnitChartExtraction x.index y ∧ HasSurfaceLimits y (sizeUnits T x.index) ∧
    Measurable w ∧ (∀ᵐ ω ∂x.law, w (x.limit ω) ≠ 0 ∧ w (x.limit ω) ≠ ∞) ∧
    y.primary.law.map (fun ω => ((y.sphere ω).1, fun g => surfaceProfiles g y (sizeUnits T x.index) ω)) =
      (x.law.map (fun ω => (x.limit ω, fun g => spatialProfiles g x T ω))).withDensity (fun r => w r.1)

abbrev repairedClause : UnitClause := presentClause

theorem withBit_measurable : Measurable fun r : S09.SphereSample × (ReadChart → SurfaceProfiles) => ((r.1, false), r.2) :=
  (measurable_fst.prodMk measurable_const).prodMk measurable_snd

/-- The present clause is weaker than the text before K47: take the bit constant. -/
theorem repaired_of_present {Ω : Type} [MeasurableSpace Ω] {x : SpatialData Ω} {T : ℕ → ℝ} (hm : Measurable (sphereRecord x T))
    (h : HasSphereCompanion x T) : HasUnitCompanionR x T := by
  obtain ⟨Ω', m, y, w, h1, h2, h3, h4, h5⟩ := h
  let _ := m
  refine ⟨Ω', m, y, fun _ => false, fun _ => false, fun r => w r.1, h1, h2, measurable_const, measurable_const, h3.comp measurable_fst, h4, ?_⟩
  have hy : Measurable (companionRecord y (sizeUnits T x.index)) :=
    h1.2.2.1.fst.prodMk (measurable_pi_iff.2 fun g => (h2 g).2.1)
  have e1 := congrArg (Measure.map fun r : S09.SphereSample × (ReadChart → SurfaceProfiles) => ((r.1, false), r.2)) h5
  have e2 := Measure.map_map withBit_measurable hy (μ := y.primary.law)
  have e3 := Measure.map_map withBit_measurable hm (μ := x.law)
  refine e2.symm.trans (e1.trans ?_)
  change _ = (x.law.map ((fun r : S09.SphereSample × (ReadChart → SurfaceProfiles) => ((r.1, false), r.2)) ∘ sphereRecord x T)).withDensity _
  rw [← e3]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have a1 : Measurable fun r : S09.SphereSample × (ReadChart → SurfaceProfiles) => w r.1 := h3.comp measurable_fst
  have a2 : Measurable fun r : (S09.SphereSample × Bool) × (ReadChart → SurfaceProfiles) => w r.1.1 := h3.comp measurable_fst.fst
  have a3 : Measurable fun r : S09.SphereSample × (ReadChart → SurfaceProfiles) => f ((r.1, false), r.2) := hf.comp withBit_measurable
  rw [lintegral_map hf withBit_measurable, lintegral_withDensity_eq_lintegral_mul _ a1 a3,
    lintegral_withDensity_eq_lintegral_mul _ a2 hf, lintegral_map (a2.mul hf) withBit_measurable]
  rfl

theorem repaired_pulls : Pulls repairedClause := present_pulls

/-- **The statement with the repaired clause**: `I01.SpatialArrayExtractionExists` itself (`extractionR_iff`). -/
def SpatialArrayExtractionExistsR : Prop :=
  ∀ T : ℕ → ℝ, (∀ k, 0 < T k) → ∀ n : ℕ → ℕ, Tendsto n atTop atTop →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (x : SpatialData Ω) (s : ℕ → ℕ), StrictMono s ∧ x.index = n ∘ s ∧ IsEarlyWith repairedClause x T

theorem extractionR_iff : SpatialArrayExtractionExistsR ↔ SpatialArrayExtractionExists := Iff.rfl

end CriticalFK.P534
