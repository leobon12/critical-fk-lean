import CriticalFK.I01StatementsChartReadouts
import CriticalFK.I01StatementsBlockExtraction
import CriticalFK.I01DefsPrimaryCompanion

/-! The steps from Sections 5 and 6 to the common experiment, one named statement
for each (asked for by M02, notes 9 to 11). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.I01

/-- Pages 70--98 and 109--111. On one probability space: the finite exploration
trees, the limit tree, the limit cells, and ONE placement of every whole sphere,
near all cells and labels at the same time. No mosaic and no second field. from:
S48.PairExtraction (P191), S09.P5_17, S09.P5_18, S10.P6_7, S10.L6_8. -/
def PrimaryExtractionExists : Prop :=
  ∀ P : ℕ → ℝ, (∀ j, 0 < P j) → Tendsto P atTop atTop →
    ∃ (r : ℕ → ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (p : PrimaryData Ω),
      StrictMono r ∧ p.scale = P ∘ r ∧ IsPrimaryExtraction p

/-- Pages 111--112. The chosen pieces converge for almost every sample and almost
every sequence of marks. No subsequence and no new space: the marks are kept
fixed, so this is a convergence theorem for given trees. from: PrimaryLabels (its node
limits), PrimaryCellComparison, ExplorationMesh, PrimaryRequests, PrimaryObservationCauchy, S08.P5_11, S09.P5_17, no ties of jumps in the limit. -/
def MosaicLimitsExist : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsPrimaryExtraction p →
    HasMosaicLimits p

/-- Pages 111--116. The finite description of a chart is constant from some size on,
for almost every sample and almost all marks; so the mass of the finite charts
converges to the mass of `stableChartEvent`. from: MosaicLimitsExist, S08.P5_11
(no coincidences of ends, no ties of jumps), FiniteFanRealization. -/
def ChartCodeStabilizes : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), (IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) → HasMosaicLimits p →
    ∀ c bound, ∀ᵐ z ∂(p.law.prod mosaicMarkLaw),
      (∀ᶠ j in atTop, z ∈ finiteChartEvent p c bound j) ∨
      (∀ᶠ j in atTop, z ∉ finiteChartEvent p c bound j)

/-- Page 119. The finite cut of a chart is Borel on the finite sample and marks;
without this `finiteChartJoint` would be the zero measure. from:
MosaicMeasurability, countable range on every size. -/
def ChartCutBorel : Prop :=
  ∀ c P, Measurable (fun z : PalmSample × MosaicMarks => finiteChartCut c z.1 P z.2)

/-- The raw extraction contains a primary one; nothing new is asked. -/
theorem PrimaryExtractionExists_of (h : RawSurfaceExtractionExists) :
    PrimaryExtractionExists := by
  intro P hP hlim
  obtain ⟨Ω, m, x, r, hr, hs, hx, _⟩ := h P (fun _ => 1) hP hlim (fun _ => one_pos)
  exact ⟨r, Ω, m, x.primary, hr, hs, hx.1.1.1⟩

/-- Primary extraction and the mosaic limits, on the same space. -/
theorem marked_of (h : PrimaryExtractionExists) (hm : MosaicLimitsExist)
    (P : ℕ → ℝ) (hP : ∀ j, 0 < P j) (hlim : Tendsto P atTop atTop) :
    ∃ (r : ℕ → ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (q : PrimaryData Ω),
      StrictMono r ∧ q.scale = P ∘ r ∧ IsMarkedPrimaryExtraction q := by
  obtain ⟨r, Ω, m, p, hr, hs, hp⟩ := h P hP hlim
  exact ⟨r, Ω, m, p, hr, hs, hp, hm Ω p hp⟩

end CriticalFK.I01
