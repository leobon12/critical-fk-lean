import CriticalFK.I01StatementsSpatial

/-! The noncircular entry to the common extraction: Section 8 conclusions
are requested on the early joint realization, before ConformalInput is known. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.I01

/-- Early joint realization, pp.91--97,124--128. from: S09.P5_16,
S09.P5_17,S09.P5_18,S09.C5_19,DecoratedDiagonal,
S08.CountableTargetCoupling,S08.CountableFreshCoupling,S10.P6_7,S10.L6_8,
L7_2_mesh,U7_5a,NormalizedSphereLaw,FieldCompanionExtension.
The finite marginal includes all tapes. No density, isotropy, or conformality
claim is among the outputs of this first measure-theoretic extraction.
Both companions (random size, and size n with a central loop) are built in the order of
RawSurfaceExtractionExists: tree and unmarked maps, then the embedded part from its
conditional law given the tree, then the finite marks near its marks. -/
def SpatialArrayExtractionExists : Prop :=
  ∀ T : ℕ → ℝ, (∀ k, 0 < T k) →
  ∀ n : ℕ → ℕ, Tendsto n atTop atTop →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (x : SpatialData Ω) (s : ℕ → ℕ),
      StrictMono s ∧ x.index = n ∘ s ∧ IsEarlySpatialExtraction x T

/-- Compact-open measurability, pp.148--150. from: ST1 finite
uniformization, S09.P5_16, DecoratedDiagonal. -/
def ExactChartBorel : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω) (T : ℕ → ℝ),
    IsEarlySpatialExtraction x T → ∀ j,
      @Measurable Ω C(ST1.Sphere,ST1.Sphere) inferInstance (borel _)
        (fun ω => ⟨x.coordinate ω j,(x.coordinate ω j).continuous⟩)

/-- Orientation and the same three marks, pp.148--150. from:
FiniteSetup,S09.P5_16,S09.P5_18,finite positive uniformization. -/
def ExactMarksOrientation : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω) (T : ℕ → ℝ),
    IsEarlySpatialExtraction x T → ∀ᵐ ω ∂x.law,
      Function.Injective (x.marks ω) ∧
      (∀ i, Tendsto (fun j => x.finiteMarks ω j i) atTop (𝓝 (x.marks ω i))) ∧
      ∀ j, S16.PositiveOrientation (x.coordinate ω j) ∧
        ∀ i, x.coordinate ω j (x.finiteMarks ω j i) = ST2.standardMarks i

/-- Density inputs on actual exact-size charts, pp.147--150. from: U8_5_volume, ExactMarksOrientation,
L8_2_similarity_actual.
This is stated before the coordinate-identification theorem. The units are positive, as in
`SpatialArrayExtractionExists`. -/
def ExactDensityBudgets : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω) (T : ℕ → ℝ), (∀ n, 0 < T n) →
    IsEarlySpatialExtraction x T →
      ∀ᵐ ω ∂x.law, S16.DensityBudgets (x.coordinate ω)

/-- L8.2 rectangle specialization, pp.144--145,149. from: U8_5_volume, ExactMarksOrientation,
L8_2_similarity_actual.
The JOINT four-direction array, not separate one-dimensional marginals,
is required. Null sets are per spatial point. -/
def L8_2_rectangles : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω) (T : ℕ → ℝ), (∀ n, 0 < T n) →
    IsEarlySpatialExtraction x T → ∀ᵐ z ∂(volume : Measure ℂ),
      S16.TrivialRotatingGerm x.law (fun ω => S16.rectangleProfile (x.coordinate ω) z)

/-- p.149, "strict rectangles, squeezed between buffered tests". At almost every point the extremal lengths of all
centred rectangles converge, not only their upper limits exist. This is the fourth clause which `S16.ConformalInput`
needs for `S16.U8_5d`. from: IsEarlySpatialExtraction (convergence of the rational tests),
ExactDensityBudgets, ExactMarksOrientation, S16.U8_5a, S16.U8_5b, S16.U8_5c, VariationalMeasurability_repaired. -/
def ExactRectanglesConverge : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω) (T : ℕ → ℝ), (∀ n, 0 < T n) →
    IsEarlySpatialExtraction x T → ∀ᵐ ω ∂x.law, ∀ᵐ z ∂(volume : Measure ℂ), ∀ (k N : ℕ) (i : Fin 4),
      Tendsto (fun n => S16.imageEL (x.coordinate ω n)
          (S16.rectangleFamily z (1 / ((k : ℝ) + 1)) ((N : ℝ) + 1) (S16.axis i)))
        atTop (𝓝 (S16.rectangleProfile (x.coordinate ω) z k N i))

/-- Section 8 input assembly, pp.148--150. from: ExactChartBorel,
ExactMarksOrientation,ExactDensityBudgets,L8_2_rectangles,ExactRectanglesConverge. -/
def ExactConformalInput : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω) (T : ℕ → ℝ), (∀ n, 0 < T n) →
    IsEarlySpatialExtraction x T → x.ConformalInput

theorem ExactChartBorel_of : ExactChartBorel := fun _ _ _ _ h => h.2.2.2.2.2

theorem ExactConformalInput_of (hb : ExactChartBorel) (hm : ExactMarksOrientation)
    (hd : ExactDensityBudgets) (hg : L8_2_rectangles)
    (hr : ExactRectanglesConverge) : ExactConformalInput := by
  intro Ω m x T hT hx
  refine ⟨hb Ω x T hx, ?_, hg Ω x T hT hx, hr Ω x T hT hx⟩
  filter_upwards [hm Ω x T hx, hd Ω x T hT hx] with ω hω hδ
  exact ⟨hδ,hω⟩

theorem CommonExtractionExists_of (he : SpatialArrayExtractionExists)
    (hc : ExactConformalInput) : CommonExtractionExists := by
  intro T hT n hn
  obtain ⟨Ω,m,x,s,hs,hi,hx⟩ := he T hT n hn
  letI := m
  exact ⟨Ω,m,x,s,hs,hi,hx.1,hc Ω x T hT hx,
    hx.2.1,hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2.1⟩

end CriticalFK.I01
