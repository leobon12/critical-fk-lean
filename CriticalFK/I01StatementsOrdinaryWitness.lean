import CriticalFK.I01DefsOrdinaryWitness

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.I01

/-- E9.9, p.167, with the actual height slabs and a measurable core.
from: OrdinaryExtractionInput, E9_9_localization, L9_4, P8_9,
ordinary upper optimum and continuity-value selection.
The witness and slab are fixed before N. This repairs the owner's demand
that the unregularized existential certificate event itself be Borel. -/
def E9_9_actual : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
      (x : OrdinaryExtractions Ω), (x.val.passage ξ.val 0).DivergingUnits →
      0 < (x.val.comparison ξ D).C 0 → (x.val.comparison ξ D).C 0 < ∞ →
      let C := ((x.val.comparison ξ D).C 0).toReal
      ∀ η₀ : ℝ, 0 < η₀ → η₀ < C →
        OrdinaryWitnessSpec x.val ξ D C η₀ (ordinaryWitnessChoice x.val ξ D C η₀)

/-- U9.5a, pp.167--168, actual ordinary metric and witness. The same
selected path works under every absolutely continuous output law.
from: E9_9_actual, P8_9, reference geodesic attainment/uniqueness,
standard-Borel selection. -/
def U9_5a_actual : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
      (x : OrdinaryExtractions Ω) (v : S18.Witness prototypeChart.1), v.Safe →
      ∀ C η : ℝ, 0 < η → η < C →
        OrdinaryGeodesicSpec x.val ξ D v C η (ordinaryGeodesic x.val ξ D v C η) ∧
        ∀ᵐ ω ∂x.val.law,
          ω ∈ v.event (x.val.passage ξ.val 0) (x.val.metric ξ D) C η →
          ∀ γ : C(ℝ,prototypeChart.1),
            S18.ArcGeodesic (x.val.metric ξ D ω) v.W v.p₀ v.p₁
              (v.length (x.val.metric ξ D ω)).toReal γ →
            γ = ordinaryGeodesic x.val ξ D v C η ω

/-- Standard-Borel ordinary realization, pp.124--128,156.
from: OrdinaryProbability, P5_18, P8_5, countable decorated Skorokhod
realization, L7_21. This is stronger than merely returning an arbitrary
measurable sample space and is needed for the conditional proposal kernels. -/
def OrdinaryStandardExtractionExists : Prop :=
  ∀ (j : ℕ → ℕ) (T : ℕ → ℝ), StrictMono j → (∀ n, 0 < T n) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (x : OrdinaryData Ω) (r : ℕ → ℕ),
      StrictMono r ∧ x.index = j ∘ r ∧ x.unit = T ∘ r ∧
      IsOrdinaryExtraction x ∧ HasOrdinaryUnitTransport x

end CriticalFK.I01
