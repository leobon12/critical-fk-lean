import CriticalFK.P470An

/-! Copy of `P854Core` for the path `jumpReadout` (P766).
P854: an abstract Markov step. The sample space is cut into countably many events; on each of them the field is a field which is independent of a
readout `X`, and everything else is a function of `X` there. Then the field is independent of everything else, under every weight. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P766.J.P854
open CriticalFK.P470
open P470 (Sep aem_map_of)

section
variable {Ω Q Y K : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Q] [MeasurableSpace Y] [MeasurableSpace K]
  {μ : Measure Ω} [IsFiniteMeasure μ] {Λ : Measure K} [IsProbabilityMeasure Λ]

/-- One event. -/
theorem core_one (hQ : Sep Q) {X : Ω → Q} (hX : AEMeasurable X μ) {E S : Set Ω} (hE : NullMeasurableSet E μ) (hS : NullMeasurableSet S μ) (hES : E ⊆ S)
    {k κ : Ω → K} (hκ : AEMeasurable κ (μ.restrict S)) {ν : Measure Q} [SFinite ν]
    (hp : (μ.restrict S).map (fun ω => (X ω, κ ω)) = ν.prod Λ) (hk : ∀ᵐ ω ∂μ, ω ∈ E → k ω = κ ω)
    {g : Ω → ℝ≥0∞} (hg : AEMeasurable g μ) {O : Set Ω} (hO : ∀ᵐ ω ∂μ, ω ∈ O)
    (hf : ∀ ω ∈ O, ∀ ω' ∈ O, X ω = X ω' → g ω = g ω' ∧ (ω ∈ E ↔ ω' ∈ E)) {C : Set K} (hC : MeasurableSet C) :
    ∫⁻ ω in E, g ω * C.indicator 1 (k ω) ∂μ = (∫⁻ ω in E, g ω ∂μ) * Λ C := by
  have hXS : AEMeasurable X (μ.restrict S) := hX.mono_measure Measure.restrict_le_self
  have hν : (μ.restrict S).map X = ν := by
    have h1 := congrArg (Measure.map Prod.fst) hp
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hXS.prodMk hκ), Measure.map_fst_prod, measure_univ, one_smul] at h1
    exact h1
  let h : Q → ℝ≥0∞ := fun q => if e : ∃ ω ∈ O, X ω = q then E.indicator g e.choose else 0
  have hh : ∀ ω ∈ O, h (X ω) = E.indicator g ω := fun ω hω => by
    have e : ∃ ω' ∈ O, X ω' = X ω := ⟨ω, hω, rfl⟩
    show (if e : ∃ ω' ∈ O, X ω' = X ω then E.indicator g e.choose else 0) = _
    rw [dite_eq_left e]
    obtain ⟨a, b⟩ := e.choose_spec
    obtain ⟨c, d⟩ := hf _ a _ hω b
    by_cases hc : ω ∈ E
    · rw [indicator_of_mem hc, indicator_of_mem (d.2 hc), c]
    · rw [indicator_of_notMem hc, indicator_of_notMem (mt d.1 hc)]
  have hha : AEMeasurable (fun ω => h (X ω)) (μ.restrict S) :=
    ((hg.indicator₀ hE).congr (hO.mono fun ω hω => (hh ω hω).symm)).mono_measure Measure.restrict_le_self
  have hhQ : AEMeasurable h ν := by rw [← hν]; exact aem_map_of hQ hXS hha
  have key : ∀ {C : Set K}, MeasurableSet C → ∫⁻ ω in E, g ω * C.indicator 1 (k ω) ∂μ = (∫⁻ q, h q ∂ν) * Λ C := by
    intro C hC
    have hi : Measurable (C.indicator (1 : K → ℝ≥0∞)) := measurable_one.indicator hC
    have h2 : ∫⁻ q, h q.1 * C.indicator 1 q.2 ∂ν.prod Λ = (∫⁻ q, h q ∂ν) * Λ C := by
      rw [lintegral_prod_mul hhQ hi.aemeasurable, lintegral_indicator_one hC]
    have hm : AEMeasurable (fun q : Q × K => h q.1 * C.indicator 1 q.2) (ν.prod Λ) :=
      (hhQ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul (hi.comp measurable_snd).aemeasurable
    rw [← h2, ← hp, lintegral_map' (by rw [hp]; exact hm) (hXS.prodMk hκ), ← lintegral_indicator₀ hE, ← lintegral_indicator₀ hS]
    refine lintegral_congr_ae ?_
    filter_upwards [hO, hk] with ω h3 h4
    by_cases hc : ω ∈ E
    · rw [indicator_of_mem hc, indicator_of_mem (hES hc)]
      show _ = h (X ω) * _
      rw [hh ω h3, indicator_of_mem hc, h4 hc]
    · rw [indicator_of_notMem hc]
      by_cases hs : ω ∈ S
      · rw [indicator_of_mem hs]
        show _ = h (X ω) * _
        rw [hh ω h3, indicator_of_notMem hc, zero_mul]
      · rw [indicator_of_notMem hs]
  rw [key hC]
  have := key MeasurableSet.univ
  simp only [indicator_univ, Pi.one_apply, mul_one, measure_univ] at this
  rw [this]

/-- **The abstract step.** -/
theorem core (hQ : Sep Q) {X : Ω → Q} (hX : AEMeasurable X μ) {E S : ℕ → Set Ω} (hE : ∀ n, NullMeasurableSet (E n) μ) (hS : ∀ n, NullMeasurableSet (S n) μ)
    (hES : ∀ n, E n ⊆ S n) (hcov : ∀ᵐ ω ∂μ, ∃ n, ω ∈ E n) (hdis : ∀ᵐ ω ∂μ, ∀ n m, ω ∈ E n → ω ∈ E m → n = m)
    {k : Ω → K} {κ : ℕ → Ω → K} (hk : AEMeasurable k μ) (hκ : ∀ n, AEMeasurable (κ n) (μ.restrict (S n)))
    (hp : ∀ n, ∃ ν : Measure Q, IsFiniteMeasure ν ∧ (μ.restrict (S n)).map (fun ω => (X ω, κ n ω)) = ν.prod Λ)
    (hkκ : ∀ᵐ ω ∂μ, ∀ n, ω ∈ E n → k ω = κ n ω) {F : Ω → Y} (hF : AEMeasurable F μ) {G : Ω → ℝ≥0∞} (hG : AEMeasurable G μ) (hG1 : ∀ ω, G ω ≤ 1)
    {O : Set Ω} (hO : ∀ᵐ ω ∂μ, ω ∈ O) (hf : ∀ ω ∈ O, ∀ ω' ∈ O, X ω = X ω' → F ω = F ω' ∧ G ω = G ω' ∧ ∀ n, ω ∈ E n ↔ ω' ∈ E n) :
    (μ.withDensity G).map (fun ω => (F ω, k ω)) = ((μ.withDensity G).map F).prod Λ := by
  have hac := withDensity_absolutelyContinuous μ G
  have : IsFiniteMeasure (μ.withDensity G) := isFiniteMeasure_withDensity
    (((lintegral_mono hG1).trans_lt (by rw [lintegral_const, one_mul]; exact measure_lt_top _ _)).ne)
  have hU : μ.restrict (⋃ n, E n) = μ := by
    rw [Measure.restrict_congr_set (t := univ), Measure.restrict_univ]
    exact eventuallyEqSet_iff.2 (hcov.mono fun ω hω => ⟨fun _ => mem_univ _, fun _ => mem_iUnion.2 hω⟩)
  have hd : Pairwise (Function.onFun (AEDisjoint μ) E) := fun n m hnm => by
    refine measure_mono_null (t := {ω | ¬ ∀ n m, ω ∈ E n → ω ∈ E m → n = m}) (fun ω hω hc => hnm (hc n m hω.1 hω.2)) hdis
  have hsum : ∀ f : Ω → ℝ≥0∞, ∫⁻ ω, f ω ∂μ = ∑' n, ∫⁻ ω in E n, f ω ∂μ := fun f => by
    conv_lhs => rw [← hU]
    exact lintegral_iUnion₀ hE hd f
  symm
  refine Measure.prod_eq fun A C hA hC => ?_
  have nA : NullMeasurableSet (F ⁻¹' A) μ := hF.nullMeasurable hA
  have nC : NullMeasurableSet (k ⁻¹' C) μ := hk.nullMeasurable hC
  have hg : AEMeasurable ((F ⁻¹' A).indicator G) μ := hG.indicator₀ nA
  have nAC : NullMeasurableSet ((fun ω => (F ω, k ω)) ⁻¹' A ×ˢ C) μ := nA.inter nC
  rw [Measure.map_apply_of_aemeasurable ((hF.mono_ac hac).prodMk (hk.mono_ac hac)) (hA.prod hC), Measure.map_apply_of_aemeasurable (hF.mono_ac hac) hA,
    withDensity_apply₀ _ nAC, withDensity_apply₀ _ nA,
    ← lintegral_indicator₀ nAC, ← lintegral_indicator₀ nA, hsum, hsum, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun n => ?_
  obtain ⟨ν, hν, hν'⟩ := hp n
  rw [← core_one hQ hX (hE n) (hS n) (hES n) (hκ n) hν' (hkκ.mono fun ω h => h n) hg hO (fun ω h1 ω' h2 h3 => by
    obtain ⟨a, b, c⟩ := hf ω h1 ω' h2 h3
    refine ⟨?_, c n⟩
    simp only [indicator, mem_preimage, a, b]) hC]
  refine lintegral_congr fun ω => ?_
  by_cases h1 : F ω ∈ A <;> by_cases h2 : k ω ∈ C <;> simp [indicator, h1, h2]

end
end CriticalFK.P766.J.P854
