import CriticalFK.P1152Kernel
import LQGMetric.Prob.CondIndepEv

/-! Regular conditional probabilities given a countably generated
sigma-algebra: what survives on almost every fibre. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace CriticalFK.P1210

/-- A real code of a countably generated sigma-algebra. -/
theorem exists_code {Ω : Type} (m : MeasurableSpace Ω)
    (hc : @MeasurableSpace.CountablyGenerated Ω m) :
    ∃ X : Ω → ℕ → Bool, MeasurableSpace.comap X inferInstance = m := by
  classical
  let s := @MeasurableSpace.natGeneratingSequence Ω m hc
  have hs : ∀ n, MeasurableSet[m] (s n) := @MeasurableSpace.measurableSet_natGeneratingSequence Ω m hc
  refine ⟨fun x n => decide (x ∈ s n), le_antisymm ?_ ?_⟩
  · refine Measurable.comap_le (@Measurable.of_eval Ω ℕ (fun _ => Bool) m _ _ fun n => ?_)
    refine @measurable_to_bool Ω m _ ?_
    convert hs n using 1
    ext x; simp
  · conv_lhs => rw [← @MeasurableSpace.generateFrom_natGeneratingSequence Ω m hc]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨(fun f : ℕ → Bool => f n) ⁻¹' {true},
      measurable_pi_apply n (measurableSet_singleton true), ?_⟩
    ext x; simp [s]

/-- Zero-one values pass from generators to the generated sigma-algebra. -/
theorem zero_one {Ω : Type} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ)
    {S : Set (Set Ω)} (hS : MeasurableSpace.generateFrom S = m)
    (Q : Measure Ω) [IsProbabilityMeasure Q] (h : ∀ E ∈ S, Q E = 0 ∨ Q E = 1)
    (E : Set Ω) (hE : MeasurableSet[m] E) : Q E = 0 ∨ Q E = 1 := by
  subst hS
  induction E, hE using MeasurableSpace.generateFrom_induction with
  | hC E hE _ => exact h E hE
  | empty => exact Or.inl measure_empty
  | compl E hE ih =>
    rw [prob_compl_eq_one_sub (hm _ hE)]
    rcases ih with h | h <;> simp [h]
  | iUnion f _ ih =>
    by_cases h1 : ∃ n, Q (f n) = 1
    · obtain ⟨n, hn⟩ := h1
      exact Or.inr (le_antisymm prob_le_one (hn ▸ measure_mono (subset_iUnion f n)))
    · exact Or.inl (measure_iUnion_null fun n => (ih n).resolve_right fun h => h1 ⟨n, h⟩)

/-- What is used of the fibres `κ` of `P` over `m`. -/
structure Fibres {Ω : Type} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) (κ : Ω → Measure Ω) : Prop where
  prob : ∀ x, IsProbabilityMeasure (κ x)
  ae : ∀ p : Ω → Prop, (∀ᵐ y ∂P, p y) → ∀ᵐ x ∂P, ∀ᵐ y ∂κ x, p y
  positive : ∀ N : Set Ω, MeasurableSet N → 0 < P N → ∀ p : Ω → Prop, (∀ᵐ x ∂P, p x) →
    ∃ x, p x ∧ 0 < κ x N
  frozen : ∀ᵐ x ∂P, ∀ E : Set Ω, MeasurableSet[m] E → κ x E = 0 ∨ κ x E = 1
  integral : ∀ (m' : MeasurableSpace Ω), m ≤ m' → m' ≤ mΩ →
    @MeasurableSpace.CountablyGenerated Ω m' → ∀ (ι : Type) [Countable ι] (G : Set Ω),
    MeasurableSet[m'] G → ∀ F : ι → Ω → ℂ, (∀ j, Integrable (F j) P) →
    (∀ᵐ x ∂P, ∀ j, Integrable (F j) (κ x)) →
    (∀ j, ∀ A : Set Ω, MeasurableSet[m'] A → A ⊆ G → ∫ y in A, F j y ∂P = 0) →
    ∀ᵐ x ∂P, ∀ A : Set Ω, MeasurableSet[m'] A → A ⊆ G → ∀ j, ∫ y in A, F j y ∂κ x = 0

theorem exists_fibres {Ω : Type} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    (hc : @MeasurableSpace.CountablyGenerated Ω m) : ∃ κ : Ω → Measure Ω, Fibres m P κ := by
  classical
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  obtain ⟨X, hX⟩ := exists_code m hc
  have hXm : Measurable[m] X := hX ▸ comap_measurable X
  have hXa : Measurable X := hXm.mono hm le_rfl
  have hcomp : condDistrib id X P ∘ₘ P.map X = P := by
    simpa only [Measure.map_id] using
      condDistrib_comp_map hXa.aemeasurable (measurable_id.aemeasurable (μ := P))
  have hae : ∀ p : Ω → Prop, (∀ᵐ y ∂P, p y) → ∀ᵐ x ∂P, ∀ᵐ y ∂condDistrib id X P (X x), p y := by
    intro p hp
    rw [← hcomp] at hp
    exact ae_of_ae_map hXa.aemeasurable (Measure.ae_ae_of_ae_comp hp)
  refine ⟨fun x => condDistrib id X P (X x), fun x => inferInstance, hae, ?_, ?_, ?_⟩
  · intro N hN hpos p hp
    by_contra hn
    have hz : ∀ᵐ x ∂P, condDistrib id X P (X x) N = 0 := by
      filter_upwards [hp] with x hx
      exact nonpos_iff_eq_zero.mp (not_lt.mp fun h => hn ⟨x, hx, h⟩)
    have he : P N = ∫⁻ x, condDistrib id X P (X x) N ∂P := by
      calc
        P N = (condDistrib id X P ∘ₘ P.map X) N := by rw [hcomp]
        _ = ∫⁻ b, condDistrib id X P b N ∂P.map X :=
          Measure.bind_apply hN (condDistrib id X P).aemeasurable
        _ = _ := lintegral_map ((condDistrib id X P).measurable_coe hN) hXa
    rw [he, lintegral_congr_ae hz, lintegral_zero] at hpos
    exact lt_irrefl _ hpos
  · let s := @MeasurableSpace.natGeneratingSequence Ω m hc
    have hs : ∀ n, MeasurableSet[m] (s n) :=
      @MeasurableSpace.measurableSet_natGeneratingSequence Ω m hc
    have h1 : ∀ᵐ x ∂P, ∀ n, condDistrib id X P (X x) (s n) = 0 ∨
        condDistrib id X P (X x) (s n) = 1 := by
      refine ae_all_iff.2 fun n => ?_
      have h2 := condDistrib_ae_eq_condExp (μ := P) hXa measurable_id (hm _ (hs n))
      have h3 : P[(id ⁻¹' s n).indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap X inferInstance]
          = (s n).indicator fun _ => (1 : ℝ) := by
        refine condExp_of_stronglyMeasurable hXa.comap_le ?_
          ((integrable_const _).indicator (hm _ (hs n)))
        rw [hX]
        exact (@stronglyMeasurable_const _ _ m _ _).indicator (hs n)
      rw [h3] at h2
      filter_upwards [h2] with x hx
      by_cases hxs : x ∈ s n
      · right
        rw [indicator_of_mem hxs, measureReal_def] at hx
        rwa [ENNReal.toReal_eq_one_iff] at hx
      · left
        rw [indicator_of_notMem hxs, measureReal_def, ENNReal.toReal_eq_zero_iff] at hx
        exact hx.resolve_right (measure_ne_top _ _)
    filter_upwards [h1] with x hx E hE
    refine zero_one m hm (@MeasurableSpace.generateFrom_natGeneratingSequence Ω m hc) _ ?_ E hE
    rintro _ ⟨n, rfl⟩
    exact hx n
  · clear hcomp hae
    intro m' hmm hm' hc' ι _ G hG F hF hF' h0
    exact @P1152.ae_condDistrib_setIntegral Ω (ℕ → Bool) ι _ m' mΩ _ _ _ P _ hc' hm' X
      (hXm.mono hmm le_rfl) G hG F hF hF' h0

end CriticalFK.P1210
