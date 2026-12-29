import CriticalFK.P546Chart
import CriticalFK.P519Versions
import CriticalFK.P372
import CriticalFK.P502Reader
import CriticalFK.P03RegularChart
import CriticalFK.P193Laws

/-! P546: structural clauses of `S17.ExtractionInput` for every ordinary extraction (chart: the plane without the
marks 0 and 1): band, wider band, units, measurable reader, splicing (from `I01.PrimalReaders`), measurable metric, length metric. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P546
open I01

theorem band : S17.OrdinaryBand prototypeChart.1 shellGeometry prototypeShell := by
  refine ⟨shellGeometry_valid, by norm_num [prototypeShell], by norm_num [shellGeometry], ?_⟩
  intro z hz
  have h : dist z 10 ≤ 4 := by simpa [shellGeometry, prototypeShell] using hz
  change z ∈ (S01.sampledPlaneWindow : Set ℂ)
  rw [P03.sampledPlaneWindow_coe]
  rintro (rfl | rfl)
  · rw [dist_eq_norm] at h; norm_num at h
  · rw [dist_eq_norm] at h; norm_num at h

/-- The prototype geometry has a wider one inside the same chart. -/
theorem shellGeometry_wider : S17.WiderBand shellGeometry ⟨9/10, 21/10, 1/4, 4, 1/100, 2, 20, 0⟩ := by
  norm_num [S17.WiderBand, shellGeometry, S15.ShellGeometry.Valid]

theorem units {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x)
    (ξ : ℝ) (i : ℤ) : (x.passage ξ i).PositiveUnits := fun j =>
  mul_pos (hx.2.2.1 j) (by unfold S18.weight; positivity)

theorem reader {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x)
    (ξ : ℝ) (i : ℤ) : S17.MeasurableReader (x.passage ξ i) := by
  have hf := fun j => (hx.2.2.2.2.2.2.2.1 i j).1
  have hd (j : ℕ) (w : WalkCode) (t : unitInterval) :
      Measurable fun ω => walkDraw (x.finite i j ω).2.1 w prototypeChart t :=
    (P519.palm_measurable (f := fun y => walkDraw y.2 w prototypeChart t)
      fun _ => P502.walkDraw_measurable w prototypeChart t).comp (hf j)
  refine ⟨fun _ => inferInstance, fun j w => ?_, fun _ _ => measurable_const, hd,
    fun j w a => hd j w _⟩
  exact (P519.palm_measurableSet (p := fun y => walkAvailable y.2 w prototypeChart)
    fun _ => P502.walkAvailable_measurableSet w prototypeChart).preimage (hf j)

instance : Nonempty S09.SphereSample := by
  have := P193.sphereSamplingLaw_probability
  exact nonempty_of_isProbabilityMeasure S09.sphereSamplingLaw

/-- One finite map, as data on a one-point space. -/
def pointData (k : ℕ) (s : FiniteSample k) : SpatialData Unit where
  index _ := k
  law := Measure.dirac ()
  finite _ _ := s
  limit _ := Classical.choice inferInstance
  placement _ _ := (P502.uniformization_homeomorph (ST1.representative s.1.1).1 s.1.2).choose

/-- Splicing speaks about one finite map at a time. -/
theorem splicing (h : I01.PrimalReaders) {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω)
    (ξ : ℝ) (i : ℤ) : S17.Splicing (x.passage ξ i) := by
  have hs := fun (ω : Ω) (j : ℕ) => (h Unit (pointData _ (x.finite i j ω).2.1)
    (fun _ => measurable_const) prototypeChart (fun _ => 1)).2
  refine ⟨⟨fun ω j w hw => (hs ω j).1.1 () 0 w hw, fun ω j w hw => (hs ω j).1.2 () 0 w hw⟩,
    fun ω j u v hu hv huv => (hs ω j).2.1 () 0 u v hu hv huv,
    fun ω j u v hu hv huv => (hs ω j).2.2.1 () 0 u v hu hv huv,
    fun ω j u g s hu hw => (hs ω j).2.2.2 () 0 u g s hu hw⟩

theorem metric_measurable {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω}
    (hx : IsOrdinaryExtraction x) {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric}
    (hD : ST2.IsCriticalDG ξ D) : Measurable (x.metric ξ D) :=
  ((P02.L2_10_of.2 ξ D hD).1.measurable _).comp
    ((Lib.N2_3R.measurable_restrictField le_top).comp
      (P519.field_measurable x hx.2.2.2.1 hx.2.2.2.2.1))

#print axioms band
#print axioms reader
#print axioms splicing
#print axioms metric_measurable
end CriticalFK.P546
