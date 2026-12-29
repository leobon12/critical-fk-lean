import CriticalFK.I01DefsOrdinaryProposals
import CriticalFK.S18StatementsVisits

/-! A single near-saturating witness is chosen before the mesh index.
Completed-measurable certificate events are represented by measurable subsets,
never by a measurable superset that could contain spurious successful hits. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.I01

def measurableCore {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Set Ω) : Set Ω := (toMeasurable μ Eᶜ)ᶜ

theorem measurableCore_subset {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (E : Set Ω) : measurableCore μ E ⊆ E := by
  simpa only [measurableCore, compl_compl] using
    compl_subset_compl.mpr (subset_toMeasurable μ Eᶜ)

theorem measurableCore_measurable {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (E : Set Ω) : MeasurableSet (measurableCore μ E) :=
  (measurableSet_toMeasurable μ Eᶜ).compl

def ordinarySlabLaw {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (k : ℕ) : Measure Ω :=
  S15.weightedPrototype x.law (fun ω => if |x.height ω| ≤ (k : ℝ) then 1 else 0)

abbrev OrdinaryWitnessChoice := ℝ × S18.Witness prototypeChart.1 × ℕ

def emptyOrdinaryWitness : S18.Witness prototypeChart.1 :=
  ⟨∅,∅,∅,ordinaryAnchor 0,ordinaryAnchor 0,0,0,0⟩

/-- These are only the witness-selection conditions in (9.9). No visit,
modification, geodesic or saving conclusion participates in the selection. -/
def OrdinaryWitnessSpec {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (C η₀ : ℝ) (a : OrdinaryWitnessChoice) : Prop :=
  let η := a.1
  let v := a.2.1
  let μ := ordinarySlabLaw x a.2.2
  let E := x.passage ξ.val 0
  let d := x.metric ξ D
  0 < η ∧ η < η₀ ∧ IsProbabilityMeasure μ ∧ v.Safe ∧
    NullMeasurableSet (v.event E d C η) μ ∧
    0 < μ (measurableCore μ (v.event E d C η)) ∧
    μ {ω | v.length (d ω) = ENNReal.ofReal v.A} = 0 ∧
    μ {ω | v.length (d ω) = ENNReal.ofReal v.A₁} = 0 ∧
    (∀ p ∈ ({v.p₀,v.p₁} : Set prototypeChart.1),
      μ {ω | v.exit (d ω) p = ENNReal.ofReal v.s₀ * v.length (d ω)} = 0) ∧
    μ {ω | S17.F_U E ω v.U v.p₀ v.p₁ =
      ENNReal.ofReal (C - η) * v.length (d ω)} = 0

def ordinaryWitnessChoice {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (C η₀ : ℝ) : OrdinaryWitnessChoice :=
  if h : ∃ a, OrdinaryWitnessSpec x ξ D C η₀ a then h.choose
    else (0,emptyOrdinaryWitness,0)

def ordinaryWitnessLaw {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (C η₀ : ℝ) : Measure Ω :=
  ordinarySlabLaw x (ordinaryWitnessChoice x ξ D C η₀).2.2

def ordinaryWitnessEvent {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (C η₀ : ℝ) : Set Ω :=
  let a := ordinaryWitnessChoice x ξ D C η₀
  measurableCore (ordinaryWitnessLaw x ξ D C η₀)
    (a.2.1.event (x.passage ξ.val 0) (x.metric ξ D) C a.1)

/-- The curve is extended constantly outside its arclength interval, exactly
as required by S18.ArcGeodesic. The selector is chosen on the full ordinary
law; all later absolutely continuous slab/output laws use the same version. -/
def OrdinaryGeodesicSpec {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (v : S18.Witness prototypeChart.1) (C η : ℝ)
    (γ : Ω → C(ℝ,prototypeChart.1)) : Prop :=
  Measurable[‹MeasurableSpace Ω›,borel (C(ℝ,prototypeChart.1))] γ ∧
    ∀ᵐ ω ∂x.law, ω ∈ v.event (x.passage ξ.val 0) (x.metric ξ D) C η →
      S18.ArcGeodesic (x.metric ξ D ω) v.W v.p₀ v.p₁
        (v.length (x.metric ξ D ω)).toReal (γ ω) ∧ range (γ ω) ⊆ v.K

def ordinaryGeodesic {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (v : S18.Witness prototypeChart.1) (C η : ℝ) : Ω → C(ℝ,prototypeChart.1) :=
  if h : ∃ γ, OrdinaryGeodesicSpec x ξ D v C η γ then h.choose
    else fun _ => ContinuousMap.const _ v.p₀

end CriticalFK.I01
