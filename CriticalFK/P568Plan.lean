import CriticalFK.P568Defs

/-! P568: independent obligations and exact assembly for the actual ordinary
all-point shell estimate. Constants are selected before the compact. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P568
open I01

/-- Replace each private proposal pool by one uniform coin, retaining the
entire field pair. Reindex the infinite product by (shell, compartment, height),
then use LocalChance and cylinder uniqueness on the countable Boolean vector.
Unsafe coordinates are false on
both sides. -/
def Gap1 : Prop :=
  I01.OrdinaryGivenFields → I01.OrdinaryProposalRealization_repaired →
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω)
    (y : ShellSystem Ω) (Ψ : Profile),
    (∀ c, MeasurableSet (y.test c)) → (∀ i, Measurable (Ψ i)) → LocalChance x.val y Ψ →
      Measurable (actualRecord x.val y) ∧ Measurable (coinRecord Ψ) ∧
      (ordinaryProposalLaw x.val).map (actualRecord x.val y) = modelLaw (fieldLaw x.val) Ψ

/-- Compare the actual ordinary field pair locally with the full-height gauge
pair. Recover the companion-kernel identity from nonzero proposal mass (the
zero fallback cannot have probability one), then use the positive Palm/height
densities and local sphere/GFF comparison from P342Handin and P54SampleLocal.
For the prototype, apply the reverse comparison at center 10, radius 1, and
absolute continuity to bounded functions 1-f, uniformly in f. P513Ordinary and
P565Fields provide the measure identities. -/
def Gap2 : Prop :=
  I01.OrdinaryProposalRealization_repaired → S15.U8_2_localclass →
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω),
    IsProbabilityMeasure (fieldLaw x.val) ∧ LocalAC (fieldLaw x.val) ∧
    ∀ ε : ℝ, 0 < ε → ∃ q : ℝ, 0 < q ∧
      ∀ f : S15.LocalPair shellWindow → ℝ≥0∞, Measurable f →
        (∫⁻ ω, (1 - f (prototype (ordinaryFields x.val ω))) ∂ordinaryFieldLaw x.val) ≤
          ENNReal.ofReal q →
        (∫⁻ t, (1 - f t) ∂S15.prototypePairLaw shellWindow 5) ≤ ENNReal.ofReal ε

/-- Extract compact-independent constants from P348.exists_fix (P348Fix):
only Rb, M₀ and the final prefactor depend on Rl; stride, delay, height, density
and the trial threshold do not. Use a one-atom catalogue and a uniform coin
for each profile. P348.Fix.ref, high_num, sel_overlap and to_one give the
estimate. The extra coarser shadows are removed by high_num; the mark mask
is irrelevant near a fixed mark-free compact at small radii. Estimated
400--600 lines, reusing the compiled stochastic estimates, not reproving them. -/
def Gap3 : Prop :=
  ∀ α : ℝ, 0 < α → ∃ p : Parameters, p.Valid ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ Ψ : Profile, (∀ i, Measurable (Ψ i)) →
      (∀ᶠ N : ℕ in atTop, ∃ G : Finset ℤ, S15.GoodLabels α N G ∧
        ∀ i ∈ G, referenceFailure Ψ i ≤ ENNReal.ofReal ε) →
      ∀ R : ℝ, 0 < R → ∀ K : Set ℂ, MarkFree K → K ⊆ Metric.ball 0 R →
        Tendsto (fun N : ℕ => modelLaw (gaugeLaw R) Ψ (bad p K N)) atTop (𝓝 0)

/-- Deterministic geometry and locality of the global shadow rule. Adapt
P348.sel_overlap (P348Sel): the earliest aligned level bounds all others
within delay levels. Outer circles of every relevant coarser intersecting
shell miss the changed disk, by 30 > 2*4+2; use P324 overlap-support lemmas.
All shadow radii are at most exp(-rate*N/2), giving one mark-free window
around K. Countable finite witnesses make bad measurable. -/
def Gap4 : Prop :=
  ∀ p : Parameters, p.Valid → Lawful p ∧ Local p

/-- Deterministic finite exhaustion after the countable cover estimate.
Enumerate GridCode and filter the first m codes by admissible p N. The
finite cover events increase to covered p K N: a finite witness is eventually
included. Exhaust the punctured plane by compact K_j, and at N choose m
large enough for all j ≤ N with an extra error 1/(N+1). Increasing codes
preserves coverage and the global overlap rule. Transfer record events back
by map_apply. -/
def Gap5 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryData Ω) (y : ShellSystem Ω)
    (p : Parameters), p.Valid → Lawful p → Measurable (actualRecord x y) →
    IsProbabilityMeasure (ordinaryProposalLaw x) →
    (∀ K : Set ℂ, MarkFree K →
      Tendsto (fun N : ℕ => ((ordinaryProposalLaw x).map (actualRecord x y))
        (bad p K N)) atTop (𝓝 0)) →
    ∃ g : AlignedGrid, g.Covers x y

/-- Transfer a vanishing bad probability using a single enclosing-window
density, with the entire independent coin vector retained. Local supplies
one W and common B_N for all sufficiently large N. Map the product measure
by localRead W; LocalAC and product absolute continuity dominate the target
by the gauge reference. Apply P348.ac_eps, as in P348.to_one (P348Transfer). -/
def Gap6 : Prop :=
  ∀ (p : Parameters) (Ψ : Profile), (∀ i, Measurable (Ψ i)) → Local p →
    ∀ μ : Measure FieldPair, IsProbabilityMeasure μ → LocalAC μ →
      (∀ R : ℝ, 0 < R → ∀ K : Set ℂ, MarkFree K → K ⊆ Metric.ball 0 R →
        Tendsto (fun N : ℕ => modelLaw (gaugeLaw R) Ψ (bad p K N)) atTop (𝓝 0)) →
      ∀ K : Set ℂ, MarkFree K →
        Tendsto (fun N : ℕ => modelLaw μ Ψ (bad p K N)) atTop (𝓝 0)

theorem P8_1_ordinary_actual_plan (h1 : CriticalFK.P568.Gap1)
    (h2 : CriticalFK.P568.Gap2) (h3 : CriticalFK.P568.Gap3)
    (h4 : CriticalFK.P568.Gap4) (h5 : CriticalFK.P568.Gap5)
    (h6 : CriticalFK.P568.Gap6) (hK : CriticalFK.I01.OrdinaryGivenFields)
    (hP : CriticalFK.I01.OrdinaryProposalRealization_repaired)
    (hL : CriticalFK.S15.U8_2_localclass) : CriticalFK.I01.P8_1_ordinary_actual := by
  intro Ω _ _ x α hα
  obtain ⟨p, hp, ε, hε, href⟩ := h3 α hα
  obtain ⟨hμ, hac, hcompare⟩ := h2 hP hL Ω x
  obtain ⟨q, hq, hqcompare⟩ := hcompare ε hε
  refine ⟨q, hq, fun y hy => ?_⟩
  obtain ⟨Ψ, hm, he, hlabels⟩ := likely_local hy
  have hlabels' : ∀ᶠ N : ℕ in atTop, ∃ G : Finset ℤ, S15.GoodLabels α N G ∧
      ∀ i ∈ G, referenceFailure Ψ i ≤ ENNReal.ofReal ε := by
    filter_upwards [hlabels] with N hN
    obtain ⟨G, hG, hf⟩ := hN
    exact ⟨G, hG, fun i hi => hqcompare (Ψ i) (hm i) (hf i hi)⟩
  obtain ⟨hlawful, hlocal⟩ := h4 p hp
  have hmodel := h6 p Ψ hm hlocal (fieldLaw x.val) hμ hac (href Ψ hm hlabels')
  obtain ⟨hmread, _, heq⟩ := h1 hK hP Ω x y Ψ hy.1 hm he
  apply h5 Ω x.val y p hp hlawful hmread (hP Ω x.val x.property.1).1
  intro K hK
  rw [heq]
  exact hmodel K hK

#print axioms P8_1_ordinary_actual_plan

end CriticalFK.P568
