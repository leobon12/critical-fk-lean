import CriticalFK.P563
import CriticalFK.P563Axes
import CriticalFK.P563Limits

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CriticalFK.P563
open I01

/-- The reference completion without any assertion about the actual limit. -/
def ReferenceShape {Ω : Type} [MeasurableSpace Ω] (L : BlockLimits Ω)
    (c : FiniteChartCode) (R : Measure (ChartRecord c)) : Prop :=
  (∀ᵐ e ∂ R, ∀ b, (e.2 b).1 = scaleParameter c b e.1.1) ∧
  ∃ (hs : ∀ b, Measurable (scaleParameter c b))
    (hμ : ∀ b, IsFiniteMeasure (L.reference c b)),
    letI := hμ
    R.map (fun e => (e.1, fun b => (e.2 b).2)) =
      (R.map Prod.fst) ⊗ₘ
        (F08.priorKernel (L.reference c) (scaleParameter c) hs).comap Prod.fst measurable_fst

/-- Density graph retaining only the scales and nuisance discrepancies. -/
def MacroGraph {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (F : LocalReaders) (c : FiniteChartCode) (bound : ℕ)
    (N : CompletionLimits c) (m : ℕ) : Prop :=
  let D := chartComparison p F c bound N
  S03.WeakLimit
    (fun j => (D.reference j).map (fun e => (e.1, D.weight m j e)))
    (N.reference.map (fun e => (e.1, D.limitWeight m e.1)))

/-- Density graph retaining the full countable payload arrays. -/
def FullGraph {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (F : LocalReaders) (c : FiniteChartCode) (bound : ℕ)
    (N : CompletionLimits c) (m : ℕ) : Prop :=
  let D := chartComparison p F c bound N
  S03.WeakLimit
    (fun j => (D.reference j).map (fun e => (e, D.weight m j e)))
    (N.reference.map (fun e => (e, D.limitWeight m e.1)))

/-- Reference completion convergence on the fixed size sequence.
Use ReferenceBlockLimits from the extraction, S13.U7_4_gaussian for the exact
completion fibres, and S12.L7_8_bridges for nuisance words. The finite sampler
is I01DefsCompletion.completedRecordLaw; P562Probability supplies its raw
probability and P562Records its measurable record. Prove tightness and identify
the completion kernel, without using any actual-density or factorization goal. -/
def Gap1 : Prop :=
  OnBlockCharts fun p F _ c => ∃ R : Measure (ChartRecord c),
    IsProbabilityMeasure R ∧
    S03.WeakLimit (fun j => completedRecordLaw c (p.scale j) (F j c)) R

/-- Identify the conditional reference kernel at any reference weak limit. The finite blocks are independent. Apply the conditional
Gaussian fibre limit S13.U7_4_gaussian and the bridge kernel limit L7_8;
P163's compatible-path convergence treats the countable payload observations.
Use F08.priorKernel/independent-block identities to retain all payloads, and
KeyScalesExact plus vanishing discrepancies for the parameter support. -/
def Gap2 : Prop :=
  OnBlockCharts fun p F L c => ∀ R : Measure (ChartRecord c),
    IsProbabilityMeasure R →
    S03.WeakLimit (fun j => completedRecordLaw c (p.scale j) (F j c)) R →
    ReferenceShape L c R

/-- Add nuisance discrepancies to the already extracted actual joint law. Use L7_12 and the geometric-run bounds from S08.L5_10,
then the endpoint LLT L7_8 to identify every subsequential discrepancy law.
ActualBlockLimits supplies the retained joint limit and its finite mass;
KeyScalesExact identifies the projection below. No independent-block
assertion about the actual law, nor CompletionLimitExists, is an input. -/
def Gap3 : Prop :=
  OnBlockCharts fun p F L c => ∀ bound, ∃ A : Measure (ChartRecord c),
    S03.WeakLimit (actualRecordLaw p F c bound) A ∧
    A.map (fun e => (e.1.1, e.2)) = (limitChartMeasure p c bound).map
      (fun z => ((L.cut c z).1, fun b => L.actual c b z))

/-- The macroscopic likelihood calculation, without payload probes. On interior chart tubes multiply the exact atom quotient
U7_4_density_atoms_actual using S03.L3_2/E3_3, S08.E5_1,
S13.U7_4_gaussian and L7_8/L7_12. Boundaries are removed by continuity
localization. Identify the limit with the MACRO marginal RN derivative;
finite truncation is min(d,m+1), not an unbounded likelihood test. -/
def Gap4 : Prop :=
  OnComparisons fun p F c bound N => (∀ j, 1 < p.scale j) →
    ∀ m, MacroGraph p F c bound N m

/-- Lift the macro density graph to all retained payloads.
Use the full reference convergence already in IsCompletionLimit and the
continuous projection e ↦ e.1. The bounded weight makes joint laws tight;
every subsequential limit projects to the given macro graph, hence its weight
equals the measurable limitWeight of its macro coordinate almost surely.
Its full-record marginal is N.reference, so this determines the whole graph.
Use isCompact_closure_of_isTightMeasureSet (Mathlib/MeasureTheory/Measure/
Prokhorov.lean), P563Topology, and P562Probability; no Gap4 proof is needed. -/
def Gap5 : Prop :=
  OnComparisons fun p F c bound N => (∀ j, 1 < p.scale j) →
    ∀ m, MacroGraph p F c bound N m → FullGraph p F c bound N m

/-- Uniform discarded ACTUAL mass for clipped likelihoods.
Use L7_12 localization, L7_8 endpoint/bridge bounds, S08.P5_11 and
S08.L5_10 with geometric-run tails. Exhaust strict valid tubes in the
finite marked law, with the fixed mark bound retained. Convert bounded
likelihood on each tube to the cutoff below. This is independent of the
weak-limit transfer Gap7 and makes no assertion about the limiting mass. -/
def Gap6 : Prop :=
  OnComparisons fun p F c bound N => (∀ j, 1 < p.scale j) →
    ∀ ε : ℝ, 0 < ε → ∃ m, ∀ᶠ j in atTop,
      (∫⁻ e, 1 - (chartComparison p F c bound N).cutoff m j e
        ∂(actualRecordLaw p F c bound j)) ≤ ENNReal.ofReal ε

/-- General truncation transfer, independent of FK.
For bounded continuous probes, compare A_j with its cutoff law using the
uniform discarded mass. Take j to infinity, then m to infinity. Monotone
convergence of min(ρ,m+1) identifies A₀ = R.withDensity ρ; finite A₀ then
makes its own cutoff tails vanish by dominated convergence. Use
P563.weakLimit_unique and Mathlib Lebesgue convergence/withDensity lemmas.
There is no conditional-independence or model-specific estimate in this gap. -/
def Gap7 : Prop :=
  ∀ (E : Type) [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [HasOuterApproxClosed E] (A : ℕ → Measure E) (A₀ R : Measure E)
    [IsFiniteMeasure R] (ρ : E → ℝ≥0∞) (f : ℕ → ℕ → E → ℝ≥0∞),
    Measurable ρ → (∀ m j, Measurable (f m j)) → (∀ m j e, f m j e ≤ 1) →
    S03.WeakLimit A A₀ →
    (∀ m, S03.WeakLimit (fun j => (A j).withDensity (f m j))
      (R.withDensity (fun e => min (ρ e) ((m : ℝ≥0∞) + 1)))) →
    (∀ ε : ℝ, 0 < ε → ∃ m, ∀ᶠ j in atTop,
      (∫⁻ e, 1 - f m j e ∂ A j) ≤ ENNReal.ofReal ε) →
    A₀ = R.withDensity ρ ∧
    ∀ ε : ℝ, 0 < ε → ∃ m : ℕ,
      (∫⁻ e, 1 - min 1 (((m : ℝ≥0∞) + 1) / ρ e) ∂ A₀) ≤ ENNReal.ofReal ε

theorem CompletionLimitExists_plan (h₁ : Gap1) (h₂ : Gap2) (h₃ : Gap3) :
    I01.CompletionLimitExists := by
  intro Ω _ p F L hex c hc bound
  obtain ⟨R, hp, hr⟩ := h₁ Ω p F L hex c hc
  obtain ⟨hs, hk⟩ := h₂ Ω p F L hex c hc R hp hr
  obtain ⟨A, ha, hm⟩ := h₃ Ω p F L hex c hc bound
  exact ⟨⟨R, A⟩, hp, hr, ha, hm, hs, hk⟩

theorem U7_4_joint_actual_plan (h₄ : Gap4) (h₅ : Gap5) :
    I01.U7_4_joint_actual := by
  intro Ω _ p F L hex c hc bound N hN hp
  apply joint_of_graph p F c bound N hN.1
  intro m
  exact h₅ Ω p F L hex c hc bound N hN hp m
    (h₄ Ω p F L hex c hc bound N hN hp m)

theorem U7_4_exhaustion_actual_plan (h₆ : Gap6) (h₇ : Gap7)
    (hd : I01.U7_4_density_actual) (hj : I01.U7_4_joint_actual) :
    I01.U7_4_exhaustion_actual := by
  intro Ω _ p F L hex c hc bound N hN hp
  have hd' := hd Ω p F L hex c hc bound N hN hp
  have hj' := hj Ω p F L hex c hc bound N hN hp
  have ht := h₆ Ω p F L hex c hc bound N hN hp
  letI : IsProbabilityMeasure N.reference := hN.1
  obtain ⟨heq, ht₀⟩ := h₇ (ChartRecord c) (actualRecordLaw p F c bound)
    N.actual N.reference (fun e => limitDensity N e.1)
    (chartComparison p F c bound N).cutoff
    ((Measure.measurable_rnDeriv _ _).comp measurable_fst)
    (fun m j => (hd'.2.2 m j).1) (fun _ _ _ => min_le_left _ _)
    hN.2.2.1 (truncated_weak p F c bound N hd' hj') ht
  exact exhaustion_of_density p F c bound N hN.2.2.1.2.1 hd' hj' heq ht ht₀

end CriticalFK.P563
