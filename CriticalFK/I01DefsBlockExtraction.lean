import CriticalFK.I01DefsChartCuts
import CriticalFK.I01DefsRawStages

/-! Intrinsic block coordinates of a decorated extraction. Reference limits
are limits of the explicit independent sampler. Actual limits retain the
whole primary input jointly. The reader family F is a free parameter; L7.20
takes for F the local passage and extremal-length readings. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.I01

/-- Data only: no convergence, density or independence fields. -/
structure BlockLimits (Ω : Type) where
  reference : (c : FiniteChartCode) → Fin c.blocks → Measure (BlockParameter × BlockPayload)
  actual : (c : FiniteChartCode) → Fin c.blocks → Ω × MosaicMarks →
    BlockParameter × BlockPayload
  /-- Axes, entry modes and actual continuation trees, jointly with the payloads. -/
  cut : (c : FiniteChartCode) → Ω × MosaicMarks → ChartCut c


def limitChartMeasure {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (c : FiniteChartCode) (bound : ℕ) : Measure (Ω × MosaicMarks) :=
  (p.law.prod mosaicMarkLaw).restrict (stableChartEvent p c bound)

def limitJointAt {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (L : BlockLimits Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks) : BlockJoint c :=
  ((p.limit z.1).tree,fun b => L.actual c b z,L.cut c z)

/-- What is read almost surely at the sample itself: tree, places of all limit cells, marks. -/
abbrev PrimaryReading := (S12.PrimaryInput × Placements) × MosaicMarks

def primaryReading {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (z : Ω × MosaicMarks) : PrimaryReading :=
  (((p.limit z.1).tree,primaryPlaces p z.1),z.2)

def limitChartJoint {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (L : BlockLimits Ω) (c : FiniteChartCode) (bound : ℕ) : Measure (BlockJoint c) :=
  (limitChartMeasure p c bound).map fun z =>
    ((p.limit z.1).tree,fun b => L.actual c b z,L.cut c z)

/-- The reference clause uses every block of every finite chart type on the
same size sequence. A block is not allowed a separate extracted subsequence. -/
def ReferenceBlockLimits {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (F : LocalReaders) (L : BlockLimits Ω) : Prop :=
  ∀ c b, IsProbabilityMeasure (L.reference c b) ∧
    S03.WeakLimit (fun j => referencePairLaw c b (p.scale j) (F j c b)) (L.reference c b)

/-- The local marking measures are finite only after the bounded-rank
restriction. This is not a claim that counting marks have probability law. The last
clause is stable convergence: payloads and cuts converge in law jointly with tree, places
and marks of the same sample (P559, 2). Convergence at almost every sample is not asked
and is not available: seeds and costs at different cut times are independent noise. -/
def ActualBlockLimits {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (F : LocalReaders) (L : BlockLimits Ω) : Prop :=
  (∀ c b, Measurable (L.actual c b)) ∧ (∀ c, Measurable (L.cut c)) ∧
  ∀ c bound,
    NullMeasurableSet (stableChartEvent p c bound) (p.law.prod mosaicMarkLaw) ∧
    IsFiniteMeasure (limitChartMeasure p c bound) ∧
    (∀ j, IsFiniteMeasure (finiteChartMeasure p c bound j)) ∧
    S03.WeakLimit (finiteChartJoint p F c bound) (limitChartJoint p L c bound) ∧
    ∀ A : Set PrimaryReading, MeasurableSet A →
      S03.WeakLimit
        (fun j => ((finiteChartMeasure p c bound j).restrict (primaryReading p ⁻¹' A)).map
          (finiteJointAt p F c j))
        (((limitChartMeasure p c bound).restrict (primaryReading p ⁻¹' A)).map
          (limitJointAt p L c))

/-- All clauses are charged to BlockExtractionExists; the Borel comparison charts are
already a clause of `IsRawChartExtraction`. In particular reference
laws cannot be picked independently of their finite sampler. The predicate
contains no posterior product assertion or density comparison. -/
def IsBlockExtraction {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (F : LocalReaders) (L : BlockLimits Ω) : Prop :=
  IsMarkedPrimaryExtraction p ∧ (F.Borel ∧ HasMeasurableCharts p) ∧ ReferenceBlockLimits p F L ∧ ActualBlockLimits p F L

end CriticalFK.I01
