import CriticalFK.P170Nest
import CriticalFK.P170Literature

/-! P170: the law of the nested construction is determined by its description. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P170
open S08 ST3

/-- The loop integral over loops which stay in the interiors of the loops of a collection. -/
theorem measurable_domIntegral {f : Loop → ℝ≥0∞} (hf : Measurable f) :
    ∃ Φ : LoopCollection → ℝ≥0∞, Measurable Φ ∧
      ∀ Γ : LoopCollection, Γ.IsSimpleDisjoint → brownianLoopIntegral (dom Γ) f = Φ Γ := by
  let G : LoopCollection × Loop → ℝ≥0∞ := domPairs.indicator fun p => f p.2
  have hG : Measurable G := (hf.comp measurable_snd).indicator measurableSet_domPairs
  let κ : Measure WienerPath := BouRabeeGwynne.euclideanWienerLaw 2
  have m0 : Measurable fun q : ((LoopCollection × ℂ) × ℝ) × WienerPath => G (q.1.1.1, bridgeLoop q.1.1.2 q.1.2 q.2) :=
    hG.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk (bridgeLoop_measurable.comp
      ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
  have m1 : Measurable fun q : (LoopCollection × ℂ) × ℝ => ENNReal.ofReal (1 / (4 * Real.pi * q.2 ^ 2)) *
      ∫⁻ W, G (q.1.1, bridgeLoop q.1.2 q.2 W) ∂κ :=
    (by fun_prop : Measurable fun q : (LoopCollection × ℂ) × ℝ => ENNReal.ofReal (1 / (4 * Real.pi * q.2 ^ 2))).mul
      (m0.lintegral_prod_right' (ν := κ))
  refine ⟨fun Γ => ∫⁻ z : ℂ, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (1 / (4 * Real.pi * t ^ 2)) *
      ∫⁻ W, G (Γ, bridgeLoop z t W) ∂κ, ?_, fun Γ hΓ => ?_⟩
  · exact Measurable.lintegral_prod_right' (f := fun q : LoopCollection × ℂ => ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (1 / (4 * Real.pi * t ^ 2)) * ∫⁻ W, G (q.1, bridgeLoop q.2 t W) ∂κ)
        (m1.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ))))
  · refine lintegral_congr fun z => lintegral_congr fun t => congrArg _ (lintegral_congr fun W => ?_)
    by_cases h : (bridgeLoop z t W).trace ⊆ dom Γ
    · rw [ite_eq_left h]
      exact (indicator_of_mem ((mem_domPairs hΓ _).2 h) (fun p : LoopCollection × Loop => f p.2)).symm
    · rw [ite_eq_right h]
      exact (indicator_of_notMem (fun h1 => h ((mem_domPairs hΓ _).1 h1)) (fun p : LoopCollection × Loop => f p.2)).symm

theorem measurable_expNeg : Measurable expNeg := MoT.POIA.measurable_nexp

theorem measurable_loopSum {f : Loop → ℝ≥0∞} (hf : Measurable f) : Measurable fun Γ : LoopCollection => loopSum Γ f := by
  have e : (fun Γ : LoopCollection => loopSum Γ f) = fun Γ => ∫⁻ η, f η ∂countingKernel Γ := by
    funext Γ; exact (count_sum hf).symm
  rw [e]; exact hf.lintegral_kernel

/-- Finite measures on collections with the same Laplace functional are equal. -/
theorem laplace_unique {P Q : Measure LoopCollection} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ f : Loop → ℝ≥0∞, Measurable f → ∫⁻ Γ, expNeg (loopSum Γ f) ∂P = ∫⁻ Γ, expNeg (loopSum Γ f) ∂Q) : P = Q := by
  have heq : P.map P13.counting = Q.map P13.counting := by
    apply MoT.POIA.ext_measure
    intro f hf
    have hm : Measurable (fun M : Measure Loop => MoT.POIA.nexp (∫⁻ a, f a ∂M)) :=
      MoT.POIA.measurable_nexp.comp (Measure.measurable_lintegral hf)
    rw [lintegral_map hm P13.counting_measurable, lintegral_map hm P13.counting_measurable]
    simp_rw [P13.counting_integral _ f hf]
    exact h f hf
  exact P13.countingLaw_injective heq

/-- Two laws on a product which sit on the graph of one function and have the same first marginal are equal. -/
theorem graph_unique {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    {R : X → Y → Prop} (hR : ∀ x y y', R x y → R x y' → y = y') {P Q : Measure (X × Y)} [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (hP : ∀ᵐ p ∂P, R p.1 p.2) (hQ : ∀ᵐ p ∂Q, R p.1 p.2) (h : P.map Prod.fst = Q.map Prod.fst) :
    P = Q := by
  have key (P Q : Measure (X × Y)) (hP : ∀ᵐ p ∂P, R p.1 p.2) (hQ : ∀ᵐ p ∂Q, R p.1 p.2)
      (h : P.map Prod.fst = Q.map Prod.fst) : P ≤ Q := by
    obtain ⟨N, hNs, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
    have hN (p : X × Y) (hp : p ∈ Nᶜ) : R p.1 p.2 := by
      by_contra hn; exact hp (hNs hn)
    refine Measure.le_iff.2 fun B hB => ?_
    have hinj : InjOn (Prod.fst : X × Y → X) (B ∩ Nᶜ) := fun p hp q hq hpq => by
      refine Prod.ext hpq (hR p.1 _ _ (hN p hp.2) ?_)
      rw [hpq]; exact hN q hq.2
    have hC : MeasurableSet (Prod.fst '' (B ∩ Nᶜ)) := (hB.inter hNm.compl).image_of_measurable_injOn measurable_fst hinj
    calc P B ≤ P (B ∩ Nᶜ) + P N := (measure_mono fun p hp => by
            by_cases hn : p ∈ N
            · exact Or.inr hn
            · exact Or.inl ⟨hp, hn⟩).trans (measure_union_le _ _)
      _ = P (B ∩ Nᶜ) := by rw [hN0, add_zero]
      _ ≤ P (Prod.fst ⁻¹' (Prod.fst '' (B ∩ Nᶜ))) := measure_mono (subset_preimage_image _ _)
      _ = Q (Prod.fst ⁻¹' (Prod.fst '' (B ∩ Nᶜ))) := by
          rw [← Measure.map_apply measurable_fst hC, h, Measure.map_apply measurable_fst hC]
      _ ≤ Q B := by
          refine measure_mono_ae ?_
          filter_upwards [hQ] with p hp hpC
          obtain ⟨q, hq, hqp⟩ := hpC
          have h1 : q.2 = p.2 := hR p.1 _ _ (by rw [← hqp]; exact hN q hq.2) hp
          have : q = p := Prod.ext hqp h1
          exact this ▸ hq.1
  exact le_antisymm (key P Q hP hQ h) (key Q P hQ hP h.symm)

instance : PolishSpace LoopCollection := collection_polish
instance : StandardBorelSpace LoopCollection := inferInstance

/-- One stage: soup and generation. -/
abbrev Stage : Type := LoopCollection × LoopCollection

theorem outer_functional (S Γ Γ' : LoopCollection) (h : IsOuterBoundaryCollection S Γ) (h' : IsOuterBoundaryCollection S Γ') :
    Γ = Γ' := by
  have : Γ.multiplicity = Γ'.multiplicity := funext fun a => (h a).trans (h' a).symm
  cases Γ; cases Γ'; simp only at this; subst this; rfl

theorem generations_functional (H : NestingHistory) (Γ Γ' : LoopCollection) (h : IsAllGenerations H Γ)
    (h' : IsAllGenerations H Γ') : Γ = Γ' := by
  have : Γ.multiplicity = Γ'.multiplicity := funext fun a => by
    have := (h a).trans (h' a).symm
    exact_mod_cast this
  cases Γ; cases Γ'; simp only at this; subst this; rfl

/-- The first `n` stages. -/
def past (n : ℕ) (ω : NestingSample) : Fin n → Stage := fun i => ω.1 i

theorem measurable_past (n : ℕ) : Measurable (past n) :=
  measurable_pi_iff.2 fun i => (measurable_pi_apply (i : ℕ)).comp measurable_fst

end CriticalFK.P170
