import CriticalFK.I01DefsRawSurface
import CriticalFK.I01DefsCommon
import CriticalFK.S15DefsCharts

/-! Physical all-curve Section 8 readers. Planar extensions are confined to
their genuine chart domains. Their values outside those domains are never used. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01

/-- A geometric continuous extension only. No density or probability property
is used to select it; Tietze supplies the separate existence obligation. -/
def planeExtension (R : ℝ) : C(ST1.Sphere,ℂ) :=
  if h : ∃ f : C(ST1.Sphere,ℂ), ∀ z : ℂ, ‖z‖ ≤ R → f (pt z) = z
  then h.choose else ContinuousMap.const _ 0

def chartOrdinaryTest (R : ℝ) (U : Set ℂ) : Prop :=
  IsOpen U ∧ IsCompact (closure U) ∧ closure U ⊆ Metric.ball 0 R ∧
    0 ∉ closure U ∧ 1 ∉ closure U

def chartAllowedRing (R : ℝ) (r : S15.RoundRing) : Prop :=
  r.innerRatio = 1 ∧ r.outerRatio = 2 ∧
  Metric.closedBall r.center (4*r.radius) ⊆ Metric.ball 0 R ∧
  0 ∉ Metric.closedBall r.center (4*r.radius) ∧
  1 ∉ Metric.closedBall r.center (4*r.radius)

def sphereChartReaders {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → ℕ → ST1.Sphere ≃ₜ ST1.Sphere) (scale : ℕ → ℝ) (R : ℝ) :
    S15.ChartReadouts Ω ST1.Sphere :=
  S15.geometricChartReadouts P (fun _ _ => S15.roundArea)
    (fun j ω => (planeExtension R).comp ⟨(f ω j).symm,(f ω j).symm.continuous⟩)
    (fun j ω => ⟨(f ω j).symm,(f ω j).symm.continuous⟩) scale
    (fun j ω => f ω j '' (pt '' Metric.ball 0 R))
    (chartAllowedRing R) (chartOrdinaryTest R)

def rawChartReaders {Ω : Type} [MeasurableSpace Ω]
    (x : RawSurfaceData Ω) (R : ℝ) : S15.ChartReadouts Ω ST1.Sphere :=
  sphereChartReaders x.primary.law (primaryCoordinate x.primary) x.primary.scale R

def exactChartReaders {Ω : Type} [MeasurableSpace Ω]
    (x : SpatialData Ω) (R : ℝ) : S15.ChartReadouts Ω ST1.Sphere :=
  sphereChartReaders x.law x.coordinate (fun j => S03.B (x.index j+1)) R

/-- The reference comparison annulus is fixed before extracting. Its image
under the actual finite coordinate is the measured annulus, not a round-ring
surrogate in the finite conformal sphere. -/
def prototypeAnnulus : C(S15.ClosedRing,ST1.Sphere) :=
  ⟨fun z => pt (10 + z.val), OnePoint.continuous_coe.comp
    (continuous_const.add continuous_subtype_val)⟩

def rawAnnulus {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    (j : ℕ) (ω : Ω) : S15.JordanRing ST1.Sphere :=
  ⟨(⟨primaryCoordinate x.primary ω j,(primaryCoordinate x.primary ω j).continuous⟩ :
    C(ST1.Sphere,ST1.Sphere)).comp prototypeAnnulus⟩

/-- Use the actual topological comparison annulus directly. The general
first-candidate convention has candidate zero; there is no smooth-approximation
selection to synchronize. Measurability and finite positive modulus are goals. -/
def rawPrototype {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) :
    S15.Prototype Ω :=
  S15.measuredPrototype x.primary.law (fun _ => 1)
    (fun _ _ => S15.roundArea) (fun j ω _ => rawAnnulus x j ω)
    (fun _ _ k => k = 0)

/-- The directional family stays inside the real chart. This repairs the
unconfined extension reader in S15.normalizedDirectionalCost. -/
def rawDirectionalCost {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    (unit : ℕ → ℝ) (R : ℝ) (ω : Ω) (z : ℂ) (θ : ℝ) (k : ℕ) : ℝ≥0∞ :=
  limsup (fun j => S15.extremalLength S15.roundArea
    {γ : S15.Curve ST1.Sphere |
      Set.range γ ⊆ (rawChartReaders x R).chartDomain j ω ∧
      ((rawChartReaders x R).project j ω).comp γ ∈
        S15.directionalFamily z θ ((2 : ℝ)^(-(k : ℤ)))} /
          ENNReal.ofReal (unit j)) atTop

/-- The measurable version is part of the early extraction, with no EL or
conformality assertion. Both forward and inverse maps use the compact-open
Borel structure, not the pointwise evaluation sigma algebra. The embedding is
drawn given the tree, independently of the finite maps (p.125), and the tree is an exploration of its marked sphere (K13). -/
def IsRawChartExtraction {Ω : Type} [MeasurableSpace Ω]
    (x : RawSurfaceData Ω) : Prop :=
  IsRawSurfaceExtraction x ∧ HasMeasurableCharts x.primary ∧ IsNeutralEmbedding x ∧
    K13.HasExploration (x.primary.law.map (surfaceInput x))

def tangentAxis (i : ℕ) : ℝ :=
  (((Encodable.decode (α := ℚ) i).getD 0 : ℚ) : ℝ)

def prototypeCompact : Set ℂ := Metric.closedBall 10 3

theorem rawPrototype_annulus {Ω : Type} [MeasurableSpace Ω]
    (x : RawSurfaceData Ω) (j : ℕ) (ω : Ω) (k : ℕ) :
    (rawPrototype x).annulusEL j ω k =
      S15.extremalLength S15.roundArea (rawAnnulus x j ω).through := rfl

end CriticalFK.I01
