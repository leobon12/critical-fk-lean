import CriticalFK.I01DefsChartReadouts

/-! Countable buffered variational observations in the raw comparison chart. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01

def rawPlacedCurve {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    (ω : Ω) (j : ℕ) (γ : S15.Curve ST1.Sphere) : S15.Curve ST1.Sphere :=
  (⟨(primaryCoordinate x.primary ω j).symm,
    (primaryCoordinate x.primary ω j).symm.continuous⟩ :
      C(ST1.Sphere,ST1.Sphere)).comp γ

def rawBufferedFamily {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    (ω : Ω) (j q k : ℕ) : Set (S15.Curve ST1.Sphere) :=
  {γ | (tests q k).Accepts (S12.curveRead (rawPlacedCurve x ω j γ))}

def rawVariationalArray {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    (ω : Ω) : S12.VariationalArray (fun _ : ℕ => ST1.Sphere) where
  area _ := S15.roundArea
  family j q k := rawBufferedFamily x ω j q k

def rawWideRing : S15.RoundRing := ⟨10,1,1/2,3⟩

def rawWideFamily {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    (ω : Ω) (j : ℕ) : Set (S15.Curve ST1.Sphere) :=
  {γ | Set.range γ ⊆ (rawChartReaders x 32).chartDomain j ω ∧
    ((rawChartReaders x 32).project j ω).comp γ ∈ rawWideRing.through}

/-- Convergence of compactified normalized observations only. Positivity,
fixed-code attainability and metric comparisons are not in this predicate. -/
def HasRawELLimits {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    (unit : ℕ → ℝ) : Prop :=
  (∀ j q k, Measurable (fun ω => (rawVariationalArray x ω).value j q k)) ∧
  ∀ᵐ ω ∂x.primary.law, ∀ q k,
    Tendsto (fun j => (rawVariationalArray x ω).value j q k / ENNReal.ofReal (unit j))
      atTop (𝓝 (liminf (fun j =>
        (rawVariationalArray x ω).value j q k / ENNReal.ofReal (unit j)) atTop))

end CriticalFK.I01
