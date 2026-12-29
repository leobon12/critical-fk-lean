import CriticalFK.S14DefsFields
import CriticalFK.S14DefsUnits
import CriticalFK.S03DefsUnits
import CriticalFK.F05Defs
import CriticalFK.S13DefsArea
import CriticalFK.S13DefsFiniteReference
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Analysis.Calculus.ContDiff.Defs

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace CriticalFK.S14

/-- Analytic clause of L7.21, p.128. For P'/P→ratio>0 the exact peeling clocks
have ratio ratio; asymptotic inverses of B_n have ratio ratio². Both integer size
sequences tend to infinity, so the zero B_1 and logarithm defaults are excluded.
from: E5_1, L5_10, L7_8. -/
def FixedUnitRatios : Prop :=
  ∀ (P P' : ℕ → ℝ) (ratio : ℝ), 0 < ratio →
    Tendsto P atTop atTop → Tendsto (fun n => P' n / P n) atTop (𝓝 ratio) →
    Tendsto (fun n => F05.peelingTime (P' n) / F05.peelingTime (P n))
      atTop (𝓝 ratio) ∧
    ∀ (v v' : ℕ → ℕ), Tendsto v atTop atTop → Tendsto v' atTop atTop →
      Tendsto (fun n => S03.B (v n) / P n) atTop (𝓝 1) →
      Tendsto (fun n => S03.B (v' n) / P' n) atTop (𝓝 1) →
      Tendsto (fun n => (v' n : ℝ) / v n) atTop (𝓝 (ratio ^ 2))

/-- General conditional-law part of L7.21. Changing positive parameter density
and relabeling parameters/readouts leaves the payload conditional law unchanged
under exactly those relabelings. Cost relabeling is an explicit independent map.
Equality is a.e. in the transported parameter law, never at arbitrary null values.
from: D7_14, L7_16; conditional disintegration. -/
def ParameterDensityConversion : Prop :=
  ∀ (S V S' V' : Type) [MeasurableSpace S] [MeasurableSpace V]
    [MeasurableSpace S'] [MeasurableSpace V']
    [StandardBorelSpace V] [Nonempty V]
    [StandardBorelSpace V'] [Nonempty V']
    (P : Measure (S × V)) [IsProbabilityMeasure P]
    (e : S ≃ᵐ S') (f : V ≃ᵐ V') (r : S → ℝ≥0∞),
    Measurable r → (∀ᵐ s ∂P.map Prod.fst, 0 < r s ∧ r s < ⊤) →
    (∫⁻ s, r s ∂P.map Prod.fst) = 1 →
    ∃ (Q : Measure (S' × V')) (hQ : IsProbabilityMeasure Q),
      letI := hQ
      Q = (P.withDensity (fun p => r p.1)).map (fun p => (e p.1, f p.2)) ∧
      ∀ᵐ s ∂Q.map Prod.fst,
        condDistrib Prod.snd Prod.fst Q s =
          (condDistrib Prod.snd Prod.fst P (e.symm s)).map f

/-- Same-experiment conversion clause of L7.21, p.128. S13's actual
length/time/area/cost coordinates are relabeled by their explicit four factors.
The raw law is retained at each exact size, including its word, run and filling
marks. The conditional comparison is ParameterDensityConversion, with densities
depending only on the conditioned parameters. No graph-cost scale invariance.
from: E5_1, L5_10, L7_8, D7_14, L7_16. -/
def SameRawUnitConversion : Prop :=
  ∀ (R : Type) [MeasurableSpace R] (μ : Measure R)
    (coordinates : R → ℝ × ℝ × ℝ × ℝ) (ratio costRatio : ℝ),
    Measurable coordinates → 0 < ratio → 0 < costRatio →
    (μ.map coordinates).map (S13.convertUnits ratio costRatio) =
      μ.map (fun x => S13.convertUnits ratio costRatio (coordinates x)) ∧
    (∀ x, S13.convertUnits ratio costRatio (coordinates x) =
      ((coordinates x).1 / ratio, (coordinates x).2.1 / ratio,
        (coordinates x).2.2.1 / ratio ^ 2, (coordinates x).2.2.2 / costRatio))

/-- Exact raw reference change of density, p.128. Words, conditional step
decorations and individual runs at fixed sizes cancel literally. Only sweep
counts and chunk outer counts enter this density. Completion Gaussian factors
are separately conditioned parameters in D7.14/L7.16.
from: E5_1, D7_14, L7_16. -/
def RawReferenceUnitDensity : Prop :=
  ∀ (Decoration : Type) (sweeps chunks : ℕ)
    (p : S08.RawMove → Decoration → ℝ≥0∞),
    (∀ move decoration, p move decoration < ⊤) →
    ∀ P P' : ℝ, 1 < P → 1 < P' →
    ∀ a : S13.RawReferenceStage Decoration sweeps chunks,
      S13.rawReferenceMass p P' a =
        ((∏ i, S13.positiveCountMass (F05.peelingTime P') (a.1.1 i) /
            S13.positiveCountMass (F05.peelingTime P) (a.1.1 i)) *
         (∏ j, S13.positiveCountMass P' (a.2.1 j) /
            S13.positiveCountMass P (a.2.1 j))) * S13.rawReferenceMass p P a

/-- General fixed-unit mechanisms, p.128. No actual-reference density
identification is smuggled into the parameter-density theorem's hypotheses.
from: E5_1, L5_10, L7_8, D7_14, L7_16. -/
def FixedUnitComparison : Prop :=
  FixedUnitRatios ∧ SameRawUnitConversion ∧ RawReferenceUnitDensity ∧
    ParameterDensityConversion

/-- Actual reference-version clause, p.128. The two COMMON extractions have a
positive smooth density depending only on conditioned continuous parameters.
The density is normalized and bounded above/below on every positive compact
tube. The actual payload posteriors agree under the supplied unit relabelings.
This identification is a conclusion, not a hypothesis asserting L7.16.
from: E5_1, L5_10, L7_8, D7_14, L7_16, FixedUnitComparison. -/
def ReferenceUnitVersions {S V : Type} [MeasurableSpace S] [MeasurableSpace V]
    [StandardBorelSpace V] [Nonempty V] {d : ℕ}
    (D : UnitReferenceProblem S V d) : Prop :=
  0 < D.ratio → Tendsto D.perimeter atTop atTop →
  Tendsto (fun n => D.newPerimeter n / D.perimeter n) atTop (𝓝 D.ratio) →
  ∃ (h₀ : IsProbabilityMeasure D.law) (h₁ : IsProbabilityMeasure D.newLaw),
    letI := h₀
    letI := h₁
    Measurable D.continuousParameters ∧ IsOpen D.positiveDomain ∧
    (∀ᵐ s ∂D.law.map Prod.fst, D.continuousParameters s ∈ D.positiveDomain) ∧
    ∃ density : (Fin d → ℝ) → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) density D.positiveDomain ∧
      (∀ θ ∈ D.positiveDomain, 0 < density θ) ∧
      (∀ K : Set (Fin d → ℝ), IsCompact K → K ⊆ D.positiveDomain →
        ∃ c C : ℝ, 0 < c ∧ ∀ θ ∈ K, c ≤ density θ ∧ density θ ≤ C) ∧
      (∫⁻ s, ENNReal.ofReal (density (D.continuousParameters s)) ∂D.law.map Prod.fst) = 1 ∧
      D.newLaw = (D.law.withDensity (fun p =>
        ENNReal.ofReal (density (D.continuousParameters p.1)))).map
          (fun p => (D.parameterRelabel p.1, D.payloadRelabel p.2)) ∧
      ∀ᵐ s ∂D.newLaw.map Prod.fst,
        condDistrib Prod.snd Prod.fst D.newLaw s =
          (condDistrib Prod.snd Prod.fst D.law (D.parameterRelabel.symm s)).map
            D.payloadRelabel

/-- L7.21, p.128. Fixed positive perimeter ratios convert time linearly,
area quadratically, and transport the conditional versions of the same raw
experiments by parameter densities and explicit readout relabelings.
from: E5_1, L5_10, L7_8, D7_14, L7_16. -/
def L7_21 {S V : Type} [MeasurableSpace S] [MeasurableSpace V]
    [StandardBorelSpace V] [Nonempty V] {d : ℕ}
    (D : UnitReferenceProblem S V d) : Prop :=
  FixedUnitComparison ∧ ReferenceUnitVersions D

end CriticalFK.S14
