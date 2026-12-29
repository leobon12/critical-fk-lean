import CriticalFK.P701Defs
import CriticalFK.P1625Reading

/-! P701: the pieces of the plan, with their real names. Comments: `P701Plan.lean`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P701
open I01

/-- One subsequence of sizes with block extractions of two surfaces for one reading of blocks. -/
def CommonBlocks : Prop :=
  ∀ (κ κ' : SurfaceKind) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
    (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (T : CostUnits) (Φ : UnitReading),
    IsSurface κ x → IsSurface κ' y → T.Positive → HasSurfaceLimits x T → HasSurfaceLimits y T →
    IsProfileReading Φ →
    ∃ (r : ℕ → ℕ) (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
      (x' : RawSurfaceData Ω₁) (y' : RawSurfaceData Ω₂) (L : BlockLimits Ω₁) (N : BlockLimits Ω₂),
      StrictMono r ∧ x'.primary.scale = x.primary.scale ∘ r ∧ y'.primary.scale = y.primary.scale ∘ r ∧
      x'.primary.law.map (fun ω => (surfaceInput x' ω,fun g => surfaceProfiles g x' (T.restrict r) ω)) =
        x.primary.law.map (fun ω => (surfaceInput x ω,fun g => surfaceProfiles g x T ω)) ∧
      y'.primary.law.map (fun ω => (surfaceInput y' ω,fun g => surfaceProfiles g y' (T.restrict r) ω)) =
        y.primary.law.map (fun ω => (surfaceInput y ω,fun g => surfaceProfiles g y T ω)) ∧
      IsSurfaceBlocks (κ.restrict r) x' (T.restrict r) (stageReaders Φ (T.restrict r)) L ∧
      IsSurfaceBlocks (κ'.restrict r) y' (T.restrict r) (stageReaders Φ (T.restrict r)) N

/-! The common continuum description. -/

/-- State, loops and central loop with the marks at 0, 1, ∞, the height, the tree, the marks of a chart. -/
abbrev ChartView := (MarkedTarget × S12.PrimaryInput) × MosaicMarks

def treeView {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (ω : Ω) : MarkedTarget × S12.PrimaryInput :=
  (markedTarget (x.sphere ω) (x.height ω),(x.primary.limit ω).tree)

def chartView {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (s : Ω × MosaicMarks) : ChartView :=
  (treeView x s.1,s.2)

/-- The law of the tree given the marked sphere, and Borel functions which read a chart from sphere, tree and marks. -/
structure ViewData where
  tree : Kernel MarkedTarget S12.PrimaryInput
  stable : FiniteChartCode → Set ChartView
  cut : (c : FiniteChartCode) → ChartView → ChartCut c
  places : (c : FiniteChartCode) → Fin c.blocks → ChartView → ℕ → ℕ → Bool
  protects : (c : FiniteChartCode) → Fin c.blocks → Set ℂ → Set ChartView

/-- V serves every surface, of random size and with exactly n edges, on every sequence of scales. -/
def ViewData.IsUniversal (V : ViewData) : Prop :=
  IsMarkovKernel V.tree ∧ (∀ c, MeasurableSet (V.stable c) ∧ Measurable (V.cut c) ∧
    ∀ b, Measurable (V.places c b) ∧ ∀ K, IsCompact K → MeasurableSet (V.protects c b K)) ∧
  (∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
    x.primary.law.map (treeView x) =
      (x.primary.law.map fun ω => markedTarget (x.sphere ω) (x.height ω)) ⊗ₘ V.tree) ∧
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits)
    (F : LocalReaders) (L : BlockLimits Ω), IsSurfaceBlocks κ x T F L →
    ∀ c : FiniteChartCode, c.Separable → c.HasReservoir →
      (∀ᵐ s ∂x.primary.law.prod mosaicMarkLaw,
        s ∈ (⋃ bound, stableChartEvent x.primary c bound) ↔ chartView x s ∈ V.stable c) ∧
      ∀ᵐ s ∂allChartMeasure x.primary c, L.cut c s = V.cut c (chartView x s) ∧
        ∀ b, blockPlaces .marks x c b s = V.places c b (chartView x s) ∧
          ∀ K : Set ℂ, IsCompact K → (BlockProtects .marks x c b K s ↔ chartView x s ∈ V.protects c b K)

def UniversalView : Prop := ∃ V : ViewData, V.IsUniversal

/-- pp.136--137: a smooth change of the real field keeps loops, sources and cuts. -/
def SharedWeyl : Prop :=
  ∀ V : ViewData, V.IsUniversal →
  ∀ (κ κ' : SurfaceKind) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
    (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (T T' : CostUnits) (F F' : LocalReaders)
    (L : BlockLimits Ω) (N : BlockLimits Ω') (t : ℝ), IsSurfaceBlocks κ x T F L → IsSurfaceBlocks κ' y T' F' N →
    0 < t → Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 t) →
    ∀ (K : Set ℂ) (U : Window), IsCompact K → K ⊆ (U : Set ℂ) →
    ∀ P : Measure (Fields × Fields), IsProbabilityMeasure P →
      P.map Prod.fst ≪ fieldsLaw x → P.map Prod.snd ≪ fieldsLaw y →
      (∀ᵐ p ∂P, p.1.2 = p.2.2 ∧ ∃ f, IsWeylChange U (-Real.log t) f ∧ p.2.1 = p.1.1 + regular ⊤ f) →
      ∃ Λ : Measure (Pt Ω × Pt Ω'), IsLift x y P Λ ∧
        (fieldsLaw x ≪ P.map Prod.fst → fieldInputLaw .marks x ≪ Λ.map fun q => ptInput x q.1) ∧
        (fieldsLaw y ≪ P.map Prod.snd → fieldInputLaw .marks y ≪ Λ.map fun q => ptInput y q.2) ∧
        ∀ᵐ q ∂Λ, ∃ c b, SamePieces x y 0 1 K U c b (ptChart q.1,ptChart q.2) ∧
          SameNames L N c b (ptChart q.1,ptChart q.2)

/-- p.139: the same for a change of the real field in small balls, after a similarity of the plane. -/
def SharedBalls : Prop :=
  ∀ V : ViewData, V.IsUniversal →
  ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
    (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (T T' : CostUnits) (F F' : LocalReaders)
    (L : BlockLimits Ω) (N : BlockLimits Ω') (t : ℝ), IsSurfaceBlocks .free x T F L → IsSurfaceBlocks .free y T' F' N →
    0 < t → Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 t) →
    ∀ (z a : ℂ) (K : Set ℂ) (U : Window), a ≠ 0 → IsCompact K → K ⊆ (U : Set ℂ) →
    ∀ (S : Finset ℂ) (ρ : ℕ → ℝ), (∀ n, 0 < ρ n) → Tendsto ρ atTop (𝓝 0) →
      (∀ n, ∀ s ∈ S, Disjoint (Metric.closedBall s (ρ n)) (U : Set ℂ)) →
    ∀ P : ℕ → Measure (Fields × Fields), (∀ n, IsProbabilityMeasure (P n) ∧
      (P n).map Prod.fst ≪ fieldsLaw x ∧ fieldsLaw x ≪ (P n).map Prod.fst ∧ (P n).map Prod.snd ≪ fieldsLaw y ∧
      ∀ᵐ p ∂P n, BallChange S (ρ n) z a t p.1 p.2) →
      ∃ Λ : ℕ → Measure (Pt Ω × Pt Ω'), (∀ n, IsLift x y (P n) (Λ n) ∧
          ∀ᵐ q ∂Λ n, ∃ c b, SamePieces x y z a K U c b (ptChart q.1,ptChart q.2) ∧
            SameNames L N c b (ptChart q.1,ptChart q.2)) ∧
        fieldInputLaw .marks x ≪ Measure.sum fun n => (Λ n).map fun q => ptInput x q.1

/-- Lengths, areas and clocks in U are functions of the places and of the real field in U. -/
def EntriesFromPlaces : Prop :=
  ∀ (κ κ' : SurfaceKind) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
    (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (T T' : CostUnits) (F F' : LocalReaders)
    (L : BlockLimits Ω) (N : BlockLimits Ω') (t : ℝ), IsSurfaceBlocks κ x T F L → IsSurfaceBlocks κ' y T' F' N →
    0 < t → Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 t) →
    ∀ (z a : ℂ) (K : Set ℂ) (U : Window), a ≠ 0 → IsCompact K → K ⊆ (U : Set ℂ) →
    ∀ (A : Type) [MeasurableSpace A] (μ : Measure A) (q : A → (Ω × MosaicMarks) × (Ω' × MosaicMarks)),
      IsProbabilityMeasure μ → Measurable q →
      μ.map (fun i => (q i).1) ≪ x.primary.law.prod mosaicMarkLaw →
      μ.map (fun i => (q i).2) ≪ y.primary.law.prod mosaicMarkLaw →
      (∀ᵐ i ∂μ, restrictField U (realMarks y (q i).2.1) = restrictField U
        (shift (MoT.S03F1.comp ⊤ (fun w => z + a * w) (realMarks x (q i).1.1)) (2 * Real.log ‖a‖ + -Real.log t))) →
      ∀ᵐ i ∂μ, ∀ c b, SamePieces x y z a K U c b (q i) → SameNames L N c b (q i) → SameEntries t L N c b (q i)

/-- L7.20 with one reading which serves the moved tests too. It gives `I01.L7_20_readout_actual` (`P1625.L7_20_readout_of`). -/
def MovingReadout : Prop := ∃ Φ : UnitReading, IsProfileReading Φ ∧ P1625.IsMovedReading Φ

/-- L7.20 and L7.21 for tests moved by w ↦ z + a w. -/
def MovedKernels : Prop :=
  ∀ (κ κ' : SurfaceKind) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
    (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') [IsFiniteMeasure x.primary.law]
    [IsFiniteMeasure y.primary.law] (Φ : UnitReading) (T : CostUnits)
    (L : BlockLimits Ω) (N : BlockLimits Ω') (t : ℝ), IsProfileReading Φ → P1625.IsMovedReading Φ →
    IsSurfaceBlocks κ x T (stageReaders Φ T) L → IsSurfaceBlocks κ' y T (stageReaders Φ T) N →
    0 < t → Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 t) →
    ∀ (z a : ℂ) (K : Set ℂ) (U : Window), a ≠ 0 → IsCompact K → K ⊆ (U : Set ℂ) →
    ∀ Λ : Measure ((Ω × MosaicMarks) × (Ω' × MosaicMarks)), IsProbabilityMeasure Λ →
      Λ.map Prod.fst ≪ x.primary.law.prod mosaicMarkLaw → Λ.map Prod.snd ≪ y.primary.law.prod mosaicMarkLaw →
      ∀ᵐ q ∂Λ, (∃ c b, SamePieces x y z a K U c b q ∧ SameEntries t L N c b q) →
        condDistrib (fun ω => restrictProfiles K (surfaceProfiles .marks y T ω)) (surfaceInput y) y.primary.law
            (surfaceInput y q.2.1) =
          condDistrib (fun ω => movedProfiles z a K (surfaceProfiles .marks x T ω)) (surfaceInput x) x.primary.law
            (surfaceInput x q.1.1)

/-! Couplings of the fields alone. -/

/-- The area-one sphere next to spheres of random area with the same field on U, p.137. -/
def RefreshPlane : Prop :=
  ∀ U : Window, LeavesRoom U → ∃ P : Measure (PlaneField × PlaneField), IsProbabilityMeasure P ∧
    P.map Prod.fst ≪ freeRealLaw ∧ P.map Prod.snd = unitRealLaw ∧
    ∀ᵐ p ∂P, ∃ f, IsWeylChange U 0 f ∧ p.2 = p.1 + regular ⊤ f

/-- The class of spheres of random area is kept by similarities, up to the field near finitely many points, p.139. -/
def ZoomPlane : Prop :=
  ∀ (z a : ℂ) (t : ℝ) (c : ℂ) (R : ℝ), a ≠ 0 → 0 < t → FreeDisk z a c R →
    ∃ (S : Finset ℂ) (ρ : ℕ → ℝ), (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
      (∀ n, ∀ s ∈ S, Disjoint (Metric.closedBall s (ρ n)) (Metric.ball c R)) ∧
      ∃ P : ℕ → Measure (Fields × Fields), ∀ n, IsProbabilityMeasure (P n) ∧
        (P n).map Prod.fst = freeRealLaw.prod S10.auxiliaryLaw ∧
        (P n).map Prod.snd ≪ freeRealLaw.prod S10.auxiliaryLaw ∧
        ∀ᵐ p ∂P n, BallChange S (ρ n) z a t p.1 p.2

end CriticalFK.P701
