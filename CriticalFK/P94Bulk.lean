import CriticalFK.S04StatementsBulk
import CriticalFK.P94Convergence
import CriticalFK.P42Shift
import CriticalFK.P47LocalConvergence

/-! The interior chaos under converging continuous corrections which may depend on the field. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P94

/-- The convergence of the uncorrected measures on the given sample space. -/
lemma bulk_localWeak {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Window} {H : Ω → Fld U} (hH : Measurable H) (hL : LocGFF U (P.map H)) :
    S01.LocalWeakInProbability P (𝓝[<] (2 : ℝ)) U
      (fun γ ω => if γ ∈ Ioo (0 : ℝ) 2 then S01.normalizedChaos γ (H ω) else 0)
      (fun ω => S01.criticalChaos (H ω)) := by
  have : IsProbabilityMeasure (P.map H) :=
    (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).mpr inferInstance
  intro φ hφ
  obtain ⟨h1, h2, h3⟩ := P47.localWeak_locGFF E2_1_proved hL φ hφ
  refine ⟨fun γ => ?_, h2.comp_measurable hH, ?_⟩
  · by_cases hγ : γ ∈ Ioo (0 : ℝ) 2
    · simp only [hγ, ite_true]
      exact (h1 γ).comp_measurable hH
    · simp only [hγ, ite_false, integral_zero_measure]
      exact aemeasurable_const
  · have h4 := (P47.inMeasure_map_iff hH.aemeasurable
      (fun γ => P47.measurable_integral_normalizedChaos γ U φ.continuous.measurable)
      (P47.measurable_integral_measure (P47.measurable_criticalChaos U)
        φ.continuous.measurable)).1 h3
    refine TendstoInMeasure.congr' ?_ (ae_of_all _ fun _ => rfl) h4
    filter_upwards [P47.nearTwo_eventually] with γ hγ
    refine ae_of_all _ fun ω => ?_
    simp only [hγ, ite_true]

theorem U4_2_local_bulk_correction_of : CriticalFK.S04.U4_2_local_bulk_correction := by
  intro Ω _ P hP U H u v hH hL hu hv hc hK f hf1 hf2 hf3
  let S : Set ℝ := Ioo 0 2
  let N : ℝ → Ω → Measure ℂ := fun γ ω => if γ ∈ S then S01.normalizedChaos γ (H ω) else 0
  let F : ℝ → Ω → ℂ → ℝ := fun γ ω z => if γ ∈ S then u γ ω z else 0
  have hN (γ : ℝ) : Measurable (N γ) ∧ Measurable (fun x : Ω × ℂ => F γ x.1 x.2) := by
    by_cases hγ : γ ∈ S
    · simp only [N, F, hγ, ite_true]
      exact ⟨(P47.measurable_normalizedChaos γ U).comp hH,
        hu.comp (measurable_const.prodMk measurable_id)⟩
    · simp only [N, F, hγ, ite_false]
      exact ⟨measurable_const, measurable_const⟩
  have hNl (γ : ℝ) : ∀ᵐ ω ∂P, S01.LocalMeasure U (N γ ω) ∧ ContinuousOn (F γ ω) (points U) := by
    filter_upwards [hc] with ω hω
    by_cases hγ : γ ∈ S
    · simp only [N, F, hγ, ite_true]
      exact ⟨P47.normalizedChaos_local hγ.2 _, hω.2 γ hγ⟩
    · simp only [N, F, hγ, ite_false]
      exact ⟨⟨by simp, fun _ _ _ => by simp⟩, continuousOn_const⟩
  have hunif : ∀ K : Set ℂ, IsCompact K → K ⊆ points U → ∀ η > 0,
      Tendsto (fun γ => P {ω | ∃ z ∈ K, η < |F γ ω z - v ω z|}) (𝓝[<] (2 : ℝ)) (𝓝 0) := by
    intro K hKc hKU η hη
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hK K hKc hKU η hη)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [P47.nearTwo_eventually] with γ hγ
    apply measure_mono_ae
    filter_upwards [hc] with ω hω
    rintro ⟨z, hz, hlt⟩
    simp only [F, S, hγ, ite_true] at hlt
    have hb : BddAbove ((fun z => |u γ ω z - v ω z|) '' K) :=
      (hKc.image_of_continuousOn (((hω.2 γ hγ).sub hω.1).mono hKU).abs).bddAbove
    change η < |S04.compactSup K (fun z => u γ ω z - v ω z) - 0|
    rw [sub_zero]
    exact (hlt.trans_le (le_csSup hb (mem_image_of_mem _ hz))).trans_le (le_abs_self _)
  have h := P42.U2_1_Shift_of.2.2.2 Ω P hP U N (fun ω => S01.criticalChaos (H ω)) F v
    hN ((P47.measurable_criticalChaos U).comp hH) hv hNl
    (hc.mono fun ω hω => ⟨P47.criticalChaos_local _, hω.1⟩) (bulk_localWeak hH hL) hunif
    ⟨f, hf1⟩ ⟨hf2, hf3⟩
  apply inProbability_of_inMeasure
  refine TendstoInMeasure.congr' ?_ (ae_of_all _ fun _ => rfl) h.2.2
  filter_upwards [P47.nearTwo_eventually] with γ hγ
  filter_upwards [hc, ae_of_ae_map hH.aemeasurable (MoT.S03A9A.area_good hγ hL)] with ω hω ha
  simp only [N, F, S, hγ, ite_true, ContinuousMap.coe_mk]
  rw [P47.normalizedChaos_add hγ ha (hω.2 γ hγ)]

end CriticalFK.P94
