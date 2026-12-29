import CriticalFK.P495Plan
import CriticalFK.P191Standard

/-! P747: gluing couplings over countably many discrete cores, and the coupling over one core. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P747
open P495 S48 S09 S08 ST3

/-- Pieces over a countable measurable partition add up to a coupling of the two resampled
marginals. The set `N` need not be measurable. -/
theorem glue {X Z F S U : Type} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace F]
    [MeasurableSpace S] [Countable U] (π : Measure (X × Z)) [IsProbabilityMeasure π]
    {C : U → Set (X × Z)} (hC : ∀ u, MeasurableSet (C u)) (hd : Pairwise (Function.onFun Disjoint C))
    (hU : ⋃ u, C u = univ) {κ : X → Measure F} (hκ : Measurable κ)
    {τ : Z → Measure S} (hτ : Measurable τ) {Q : U → Measure (F × S)}
    (h₁ : ∀ u A, MeasurableSet A → Q u (Prod.fst ⁻¹' A) = ∫⁻ q in C u, κ q.1 A ∂π)
    (h₂ : ∀ u A, MeasurableSet A → Q u (Prod.snd ⁻¹' A) = ∫⁻ q in C u, τ q.2 A ∂π)
    {N : Set (F × S)} {B : Set (X × Z)} (hB : MeasurableSet B) {c : ℝ≥0∞}
    (h₃ : ∀ u, Q u N ≤ π (C u ∩ B) + c * π (C u)) :
    (Measure.sum Q).map Prod.fst = (π.map Prod.fst).bind κ ∧
      (Measure.sum Q).map Prod.snd = (π.map Prod.snd).bind τ ∧
      Measure.sum Q N ≤ π B + c := by
  refine ⟨?_, ?_, ?_⟩
  · ext A hA
    have hm : Measurable (fun x => κ x A) := (Measure.measurable_coe hA).comp hκ
    rw [Measure.map_apply measurable_fst hA, Measure.sum_apply _ (measurable_fst hA),
      tsum_congr (fun u => h₁ u A hA), ← lintegral_iUnion hC hd, hU, Measure.restrict_univ,
      Measure.bind_apply hA hκ.aemeasurable, lintegral_map hm measurable_fst]
  · ext A hA
    have hm : Measurable (fun x => τ x A) := (Measure.measurable_coe hA).comp hτ
    rw [Measure.map_apply measurable_snd hA, Measure.sum_apply _ (measurable_snd hA),
      tsum_congr (fun u => h₂ u A hA), ← lintegral_iUnion hC hd, hU, Measure.restrict_univ,
      Measure.bind_apply hA hτ.aemeasurable, lintegral_map hm measurable_snd]
  · rw [Measure.sum_apply_of_countable]
    refine (ENNReal.tsum_le_tsum h₃).trans (le_of_eq ?_)
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ← measure_iUnion hd hC, hU, measure_univ, mul_one,
      ← measure_iUnion (fun u v h => (hd h).mono inter_subset_left inter_subset_left)
        (fun u => (hC u).inter hB), ← iUnion_inter, hU, univ_inter]

theorem recordSphere_measurable (side : Bool) :
    Measurable (fun q : CutRecord × PlanTriple => recordSphere q.1 q.2 side) := by
  have hs : Measurable (fun q : CutRecord × PlanTriple => recordSide q.1 side) :=
    (measurable_of_countable (fun b : Bool => if side then !b else b)).comp
      measurable_fst.fst.snd.snd.snd
  exact ((measurable_fst.fst.fst.prodMk measurable_fst.fst.snd.fst).prodMk measurable_snd).prodMk
    (measurable_fst.fst.snd.snd.fst.prodMk hs)

/-- The base event: a placement was selected and the numbers are close. -/
def baseGood {L ε} (T : RoundSelector L ε) : Set (FiniteMarked × CutRecord) :=
  {q | (T.pick q.1 q.2).isSome = true} ∩ {q | planNumeric (20 * ε) q.1 q.2}

theorem baseGood_measurable (hrec : RecoveryFacts) {L ε} (T : RoundSelector L ε) :
    MeasurableSet (baseGood T) := T.event_measurable.inter (hrec.1 _)

/-- Stated for a general space: the search for this instance is too long on the record space. -/
theorem finite_sfinite {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    SFinite μ := inferInstance

/-- The coupling over one discrete core, with an arbitrary finite law of the records. -/
theorem piece (hker : CoreKernelFacts) (hrec : RecoveryFacts) (hpush : PushBoundFacts)
    {L : ST2.State × Loop → ℝ} {ε : ℝ} (hε : 0 < ε) (h3 : 3 * ε ≤ 1) (T : RoundSelector L ε)
    (x : FiniteMarked) (ρ : Measure CutRecord) [IsFiniteMeasure ρ]
    (hgood : ∀ᵐ r ∂ρ, RecordGood r ∧ PlanLengths L r) :
    ∃ Q : Measure (FiniteMarked × SphereMarked),
      (∀ A, MeasurableSet A → Q (Prod.fst ⁻¹' A) = ∫⁻ _, finiteResampling x A ∂ρ) ∧
      (∀ A, MeasurableSet A → Q (Prod.snd ⁻¹' A) = ∫⁻ r, sphereResampling r x.2.2 A ∂ρ) ∧
      Q {z | ¬ P191.SidesNear (20 * ε) z.1 z.2} ≤
        ρ {r | (x, r) ∉ baseGood T} + ENNReal.ofReal (12 * ε) * ρ univ := by
  have hsf : SFinite ρ := finite_sfinite ρ
  have := P189.record_standard
  have : SecondCountableTopology Sphere := P10.sphere_secondCountable
  have : PolishSpace Sphere := inferInstance
  have : MeasurableEq (FiniteMarked × SphereMarked) := inferInstance
  obtain ⟨hbad, hk⟩ := hker L ε hε T x
  obtain ⟨Γ, hΓ, hae⟩ := hk ρ hsf
  let f : CutRecord × (PlanMarks x × PlanTriple) → FiniteMarked × SphereMarked :=
    fun w => (remark x w.2.1, recordSphere w.1 w.2.2 x.2.2)
  have hf : Measurable f := ((remark_measurable x).comp measurable_snd.fst).prodMk
    ((recordSphere_measurable x.2.2).comp (measurable_fst.prodMk measurable_snd.snd))
  have hD : MeasurableSet {r | (x, r) ∉ baseGood T} :=
    (measurable_prodMk_left (baseGood_measurable hrec T)).compl
  let B : Set (CutRecord × (PlanMarks x × PlanTriple)) :=
    Prod.fst ⁻¹' {r | (x, r) ∉ baseGood T} ∪ selectorBad T x
  have hB : MeasurableSet B := (measurable_fst hD).union hbad
  refine ⟨(ρ ⊗ₘ Γ).map f, ?_, ?_, ?_⟩
  · intro A hA
    rw [Measure.map_apply hf (measurable_fst hA), Measure.compProd_apply (hf (measurable_fst hA))]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with r hr
    rw [finiteResampling, ← hr.1, Measure.map_apply (remark_measurable x) hA,
      Measure.map_apply measurable_fst (remark_measurable x hA)]
    rfl
  · intro A hA
    rw [Measure.map_apply hf (measurable_snd hA), Measure.compProd_apply (hf (measurable_snd hA))]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with r hr
    have hm : Measurable (fun p : PlanTriple => recordSphere r p x.2.2) :=
      (recordSphere_measurable x.2.2).comp measurable_prodMk_left
    rw [sphereResampling, ← hr.2.1, Measure.map_apply hm hA,
      Measure.map_apply measurable_snd (hm hA)]
    rfl
  · refine (hpush _ _ (ρ ⊗ₘ Γ) inferInstance f hf B hB
      (fun z => P191.SidesNear (20 * ε) z.1 z.2) ?_).trans ?_
    · have hg : ∀ᵐ w ∂(ρ ⊗ₘ Γ), RecordGood w.1 ∧ PlanLengths L w.1 := by
        apply ae_of_ae_map (p := fun r => RecordGood r ∧ PlanLengths L r)
          measurable_fst.aemeasurable
        change ∀ᵐ r ∂(ρ ⊗ₘ Γ).fst, _
        rw [Measure.fst_compProd]
        exact hgood
      filter_upwards [hg] with w hw hn
      have hb : (x, w.1) ∈ baseGood T := by
        by_contra h
        exact hn (Or.inl h)
      have hs : w ∉ selectorBad T x := fun h => hn (Or.inr h)
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hb.1
      refine hrec.2.2 L ε hε h3 x w.1 hw.1 hw.2 p (T.success x w.1 p hp) w.2.1 w.2.2 ?_ hb.2
      simp only [selectorBad, mem_ofPred_eq, hp, not_exists, not_le] at hs
      exact hs
    · rw [Measure.compProd_apply hB]
      calc
        _ ≤ ∫⁻ r, ({r | (x, r) ∉ baseGood T}.indicator 1 r + ENNReal.ofReal (12 * ε)) ∂ρ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with r hr
          by_cases h : (x, r) ∈ baseGood T
          · refine le_trans (measure_mono ?_) ((hr.2.2 h.1).trans le_add_self)
            rintro p (hp | hp)
            · exact (hp h).elim
            · exact hp
          · rw [indicator_of_mem (by exact h)]
            exact prob_le_one.trans le_self_add
        _ = _ := by
          rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hD, lintegral_const]

#print axioms glue
#print axioms piece
end CriticalFK.P747
