import CriticalFK.I01DefsRawBuffers
import CriticalFK.I01DefsRawStages
import CriticalFK.I01DefsSharedInput
import CriticalFK.S15StatementsCharts
import CriticalFK.S15StatementsAdapters

/-! Closed physical EL statements for the unconditioned and exact-area laws. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01

/-- Planar chart extension, p.138. from: X-Tietze on the compact image of
the closed Euclidean disk. Only a continuous extension is selected. -/
def PlaneExtensionExists : Prop :=
  ∀ R : ℝ, ∀ z : ℂ, ‖z‖ ≤ R → planeExtension R (pt z) = z

/-- Common raw spatial component, pp.124--128,142. from: P5_16,P5_17,
P5_18,D7_1,L7_2_mesh,U7_5a,DecoratedDiagonal,marked Palm unbiasing.
This is a component of CommonExtractionPackage, not an assumed new law.
Order of the construction, which gives `IsNeutralEmbedding` (p. 125): first the tree with the
finite maps WITHOUT their area marks; then the embedded part E from its conditional law
given the tree, with a fresh uniform; last the three finite marks, uniform vertices given
the map, coupled to be near the marks of E. The marks must not be drawn earlier: the cell
of a mark is seen in E, but it is not a function of the tree. Last clause: the input law of the
extraction is the one law which serves the maps of all sizes; the statements below take it as a hypothesis. -/
def RawSurfaceExtractionExists : Prop :=
  ∀ P unit : ℕ → ℝ, (∀ j, 0 < P j) → Tendsto P atTop atTop →
    (∀ j, 0 < unit j) → ∃ (Ω : Type) (_ : MeasurableSpace Ω) (x : RawSurfaceData Ω) (r : ℕ → ℕ),
      StrictMono r ∧ x.primary.scale = P ∘ r ∧ IsRawChartExtraction x ∧
        HasRawELLimits x (unit ∘ r) ∧ IsSharedInput (inputLaw x)

/-- D8.3-prototype, pp.142--143. from: RawSurfaceExtractionExists,
D8_1_EL,U8_1_conformal,SphereAnnulusAPI.
The topological comparison annulus replaces the auxiliary smooth-annulus
search; proving equivalence to those buffered comparisons is AnnulusSandwich. -/
def D8_3_prototype_realized : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω),
    IsRawChartExtraction x → S15.D8_3_prototype_realized (rawPrototype x)

/-- U8.5-transverse, p.147. from: U8_5_tangent,L8_2,U8_4_rotation,
U8_1_reciprocity,AnnulusSandwich. -/
def U8_5_transverse : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω),
    IsRawChartExtraction x → IsSharedInput (inputLaw x) → S15.U8_5_transverse (rawPrototype x)

/-- P8.3, pp.145--147. from: U8_5_transverse. -/
def P8_3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω),
    IsRawChartExtraction x → IsSharedInput (inputLaw x) → S15.P8_3 (rawPrototype x)

/-- E8.1, p.145. from: P8_3,U8_5_scale_equivalence. -/
def E8_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω),
    IsRawChartExtraction x → IsSharedInput (inputLaw x) → S15.E8_1 (rawPrototype x)

/-- REPLACED by U8_5_tangent_repaired (I01StatementsActualRecords); not to be proved.
U8.5-tangent, p.147. from: U8_5_occupation,U8_3_buffer_fixed,L7_4,
U8_1_traffic. The counterexample hypotheses are essential: the owner's bare
parameterized assertion would be false at epsilon=0 or an empty axis family. -/
def U8_5_tangent : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω),
    IsRawChartExtraction x → ∀ ε : ℝ, 0 < ε → ε < 1/4 →
    Tendsto ((rawPrototype x).quantile ε) atTop (𝓝 0) →
    HasRawELLimits x ((rawPrototype x).quantile ε) →
      S15.U8_5_tangent (rawPrototype x) ε prototypeCompact tangentAxis
        (rawDirectionalCost x ((rawPrototype x).quantile ε) 32)

/-- The sizes and the law of the comparison chart at each stage are the same for x (at r j) and for y (at j). Nothing
is asked of the joint law with the finite map or with the limit sphere, nor between two stages: an extraction can hide
fine digits of its limit in the finite maps (`P538.no_fixed_environment_diagonal`). -/
def SameChartLaws {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω)
    (y : RawSurfaceData Ω') (r : ℕ → ℕ) : Prop :=
  let _ : MeasurableSpace SphereContinuous := borel _
  y.primary.scale = x.primary.scale ∘ r ∧ ∀ j,
    y.primary.law.map (fun ω => (⟨primaryCoordinate y.primary ω j,(primaryCoordinate y.primary ω j).continuous⟩ :
        SphereContinuous)) =
      x.primary.law.map fun ω => (⟨primaryCoordinate x.primary ω (r j),
        (primaryCoordinate x.primary ω (r j)).continuous⟩ : SphereContinuous)

/-- U8.5-raw_on, pp.147--148. from: E8_1,P8_1,L7_21,L7_26,
U8_5_charge,U8_5_advance. Constants precede every ordinary test in the chart.
For C8.4 this is enough: the bound on a ring is an event of the chart of one stage. -/
def U8_5_raw_on : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsRawChartExtraction x → IsSharedInput (inputLaw x) →
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (y : RawSurfaceData Ω') (r : ℕ → ℕ),
      StrictMono r ∧ IsRawChartExtraction y ∧ SameChartLaws x y r ∧ HasRawELLimits y (fun _ => 1) ∧
      ∀ R : ℝ, 0 < R → S15.U8_5_raw_on (rawChartReaders y R)

/-- C8.4a, pp.147--148. from: U8_5_raw_on,U8_5_advance,finite atlas cover.
The spherical family contains every path, also those crossing a chart boundary. -/
def C8_4a : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω),
    IsRawChartExtraction x → IsSharedInput (inputLaw x) → HasRawELLimits x (fun _ => 1) → ∀ R : ℝ, 0 < R →
      S15.C8_4a (rawChartReaders x R).toRawReadouts

/-- C8.4b, pp.147--148. from: U8_5_raw_on,U8_2_conversion,D8_1_EL.
Ring cutoffs remain after the ring quantifier. -/
def C8_4b : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω),
    IsRawChartExtraction x → IsSharedInput (inputLaw x) → HasRawELLimits x (fun _ => 1) → ∀ R : ℝ, 0 < R →
      S15.C8_4b (rawChartReaders x R).toRawReadouts

/-- U8.5-volume, p.148. from: L7_26,L7_27,P7_19,T1_1,C8_4a,C8_4b.
The exact-area law remains the original ST1 fixed-size law. The units are positive, as in
`SpatialArrayExtractionExists`. -/
def U8_5_volume : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω) (T : ℕ → ℝ), (∀ n, 0 < T n) →
    IsEarlySpatialExtraction x T → ∀ R : ℝ, 0 < R →
      S15.U8_5_volume (exactChartReaders x R).toRawReadouts

/-- C8.4_on, pp.147--148. from: C8_4a,C8_4b,U8_5_volume.
Raw and exact experiments may have different sample spaces. This expanded
conjunction is the two-space repair of the owner's same-space signature. -/
def C8_4_on : Prop := C8_4a ∧ C8_4b ∧ U8_5_volume

end CriticalFK.I01
