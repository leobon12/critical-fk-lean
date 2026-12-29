import CriticalFK.S11DefsPools
import CriticalFK.S11DefsCallers
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Named propositions for the source construction. These are obligations,
not axioms or theorem placeholders. The elementary measure statement stays
general: SLE and critical GMC only verify its input category measures. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S11

/-- U6.sourcePools, pp. 101–102. Common category points and private remainder
samples preserve the entire product law of fresh sources in EACH extension.
Extra pools are independent of the source seeds and dense in relative support.
Repair: zero categories are never selected, and two callers within one copy
have disjoint slots even at a physical contact. from: P6.11, L4.5, P5.7. -/
def U6_sourcePools : Prop :=
  ∀ (E : Type) [MeasurableSpace E] [StandardBorelSpace E] (e₀ : E)
    (L : SourceLayout E), L.Valid →
    IsProbabilityMeasure (sourceSeedLaw e₀ L) ∧ Measurable (@sourceAt E) ∧
    (∀ s c, mixtureLaw L s c = lengthSampling (L.boundary s c)) ∧
    (∀ s, (sourceCoupling e₀ L).map (fun a => a s) =
      Measure.infinitePi (fun c => lengthSampling (L.boundary s c))) ∧
    (∀ᵐ ω ∂sourceSeedLaw e₀ L, ∀ s c k, ω.2.1 s c = k + 1 →
      k ∈ L.slots s c ∧ 0 < L.common k univ ∧ sourceAt ω s c = ω.1 k) ∧
    (∀ s c t d k (ω : SourceSeeds E),
      ω.2.1 s c = k + 1 → ω.2.1 t d = k + 1 →
      sourceAt ω s c = sourceAt ω t d) ∧
    (∀ [TopologicalSpace E] [SecondCountableTopology E] [BorelSpace E]
      (ν : Measure E), 0 < ν univ → ν univ < ⊤ →
      ∀ᵐ pool ∂densePoolLaw e₀ ν,
        ∀ V : Set E, IsOpen V → ν V ≠ 0 → ∃ n, pool n ∈ V) ∧
    (∀ (arcs : ℕ → Measure E),
      (sourcesAndPoolsLaw e₀ L arcs).map Prod.fst = sourceSeedLaw e₀ L ∧
      (sourcesAndPoolsLaw e₀ L arcs).map Prod.snd =
        Measure.infinitePi (densePoolLaw e₀ ∘ arcs))

/-- U6.localVersions, pp. 101–102 and 105, probability cut. A finite sample
range for conditional IID copies implies finite conditional support, and the
positive atoms can be listed measurably. Source-coupled copies are NOT used
as an IID sample in this assertion. from: L6.10, P6.11; finite-support argument. -/
def U6_localVersions_atoms : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (μ : Measure X) (κ : Kernel X Y), IsProbabilityMeasure μ →
    (∀ᵐ x ∂μ, IsProbabilityMeasure (κ x)) →
    (∀ᵐ x ∂μ, ∀ᵐ a ∂Measure.infinitePi (fun _ : ℕ => κ x), (range a).Finite) →
    ∃ atoms : X → List Y, Measurable atoms ∧
      ∀ᵐ x ∂μ, (atoms x).Nodup ∧
        κ x {y | y ∉ atoms x} = 0 ∧
        ∀ y, y ∈ atoms x ↔ 0 < κ x {y}

/-- D6.caller, p. 101. A caller contains its recursive state, whereas the
canonical source key and restricted cell pattern are independent of that
state and discard the absolute ancestor word. The restriction exposes the
actual two S10 half-layers. from: D6.6, P6.7, L6.8. -/
def D6_caller : Prop :=
  (∀ (E : Type) (C : UnroutedCaller) (a b : FanState E),
    (Caller.mk C a).key = (Caller.mk C b).key) ∧
  (∀ C U origins,
    points (restrictCaller C U origins).domain = points C.node.domain ∩ points U ∧
    (restrictCaller C U origins).layers = localLayer C U ∧
    (restrictCaller C U origins).grouping = componentGrouping C U ∧
    (restrictCaller C U origins).relativeDepth =
      origins.map (fun e =>
        if ((frontier (points C.node.domain) ∪ stageTrace C 0 ∪ stageTrace C 1) ∩
          points e.1).Nonempty ∧ (points C.node.domain ∩ points e.1).Nonempty
        then some ((C.depth : ℤ) - e.2) else none)) ∧
  (∀ C D U origins,
    C.node = D.node → C.depth = D.depth → C.kind = D.kind →
      C.interiorSide = D.interiorSide →
      restrictCaller C U origins = restrictCaller D U origins)

end CriticalFK.S11
