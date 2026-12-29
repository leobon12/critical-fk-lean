import CriticalFK.P98AreaPack
import CriticalFK.P99Raw

/-! P283: vague convergence and uniform tails give weak convergence with total masses along a subsequence. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
set_option autoImplicit false
namespace CriticalFK.P283
open CriticalFK.P98
open CriticalFK.S04 (finiteVersion)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem int_meas {M : Ω → Measure ℂ} (hM : Measurable M) (hf : ∀ᵐ ω ∂P, M ω univ < ⊤) {f : ℂ → ℝ} (hc : Continuous f)
    {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) : AEStronglyMeasurable (fun ω => ∫ x, f x ∂M ω) P := by
  have h1 : Measurable fun ω => (∫⁻ x, ENNReal.ofReal (f x) ∂M ω).toReal - (∫⁻ x, ENNReal.ofReal (-f x) ∂M ω).toReal :=
    (((Measure.measurable_lintegral hc.measurable.ennreal_ofReal).comp hM).ennreal_toReal).sub
      (((Measure.measurable_lintegral hc.measurable.neg.ennreal_ofReal).comp hM).ennreal_toReal)
  refine h1.aestronglyMeasurable.congr (hf.mono fun ω hω => ?_)
  have : IsFiniteMeasure (M ω) := ⟨hω⟩
  exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part
    (Integrable.of_bound hc.measurable.aestronglyMeasurable B (ae_of_all _ hB))).symm

theorem fin_of_moment {X : Ω → ℝ≥0∞} (hX : Measurable X) {q : ℝ} (hq : 0 < q) {C : ℝ≥0∞} (hC : C < ⊤) (h : ∫⁻ ω, X ω ^ q ∂P ≤ C) :
    ∀ᵐ ω ∂P, X ω < ⊤ := by
  filter_upwards [ae_lt_top (hX.pow_const _) (h.trans_lt hC).ne] with ω hω
  exact (ENNReal.rpow_lt_top_iff_of_pos hq).1 hω

theorem tight {D : Set ℂ} (hD : IsOpen D) {M : ℕ → Ω → Measure ℂ} {M₂ : Ω → Measure ℂ} (hM : ∀ n, Measurable (M n))
    (hM₂ : Measurable M₂) (hL : ∀ᵐ ω ∂P, S03A2.Vg D (fun n => M n ω) (M₂ ω)) {q : ℝ} (hq : 0 < q) {C : ℝ≥0∞} (hC : C < ⊤)
    (h1 : ∀ n, ∫⁻ ω, M n ω univ ^ q ∂P ≤ C)
    (h2 : ∀ η : ℝ≥0∞, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D ∧ ∀ n, ∫⁻ ω, M n ω Kᶜ ^ q ∂P ≤ η) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ᵐ ω ∂P, (∀ n, M n ω univ < ⊤) ∧ M₂ ω univ < ⊤ ∧
      Tendsto (fun n => finiteVersion (M (ms n) ω)) atTop (𝓝 (finiteVersion (M₂ ω))) := by
  have me : ∀ {N : Ω → Measure ℂ}, Measurable N → ∀ {A : Set ℂ}, MeasurableSet A → Measurable fun ω => N ω A :=
    fun hN _ hA => (Measure.measurable_coe hA).comp hN
  have hfin : ∀ n, ∀ᵐ ω ∂P, M n ω univ < ⊤ := fun n => fin_of_moment (me (hM n) MeasurableSet.univ) hq hC (h1 n)
  have hf₂ : ∀ᵐ ω ∂P, ∀ K, IsCompact K → K ⊆ D → M₂ ω K < ⊤ := hL.mono fun ω h => h.2.1
  have hloc : S04.LocalMeasureProbability P D atTop M M₂ := by
    intro f hf hfc hfD
    obtain ⟨B, hB⟩ := hf.bounded_above_of_compact_support hfc
    exact inProb_iff.2 (tendstoInMeasure_of_tendsto_ae (fun n => int_meas (hM n) (hfin n) hf hB)
      (hL.mono fun ω h => h.2.2 f hf hfc hfD))
  have hD₂ : ∫⁻ ω, M₂ ω D ^ q ∂P ≤ C := moment_limit hD Subset.rfl hloc hf₂
    (Eventually.of_forall fun n => (me (hM n) hD.measurableSet).aemeasurable) hq
    (Eventually.of_forall fun n => (lintegral_mono fun ω => ENNReal.rpow_le_rpow (measure_mono (subset_univ _)) hq.le).trans (h1 n))
  have hfin₂ : ∀ᵐ ω ∂P, M₂ ω univ < ⊤ := by
    filter_upwards [fin_of_moment (me hM₂ hD.measurableSet) hq hC hD₂, hL] with ω h3 h4
    have := measure_add_measure_compl (μ := M₂ ω) hD.measurableSet
    rw [h4.1, add_zero] at this
    rwa [← this]
  have hF : ∀ i : P99.TestIndex ℂ, TendstoInMeasure P (fun n ω => ∫ x, (P99.testFamily i x : ℝ) ∂M n ω) atTop
      fun ω => ∫ x, (P99.testFamily i x : ℝ) ∂M₂ ω := fun i => by
    let g : BoundedContinuousFunction ℂ ℝ := BoundedContinuousFunction.comp _ (NNReal.isometry_coe.lipschitzWith) (P99.testFamily i)
    refine inProb_iff.1 (weak_of_local hD hloc (Eventually.of_forall fun n => (hfin n).mono fun ω h K _ _ =>
      (measure_mono (subset_univ _)).trans_lt h) hf₂ (fun ε δ hε hδ => ?_) (F := fun x => g x) g.continuous.continuousOn
      g.continuous.measurable (norm_nonneg g) fun x => g.norm_coe_le_norm x)
    obtain ⟨K, hK, hKD, hT⟩ := h2 (eta q ε δ) (eta_pos hε hδ)
    have h3 : ∀ n, P {ω | ENNReal.ofReal ε < M n ω Kᶜ} ≤ ENNReal.ofReal δ := fun n =>
      prob_eta (me (hM n) hK.measurableSet.compl).aemeasurable hq hε (hT n)
    refine ⟨K, hK, hKD, Eventually.of_forall h3, ?_⟩
    have hG : IsOpen (Kᶜ ∩ D) := hK.isClosed.isOpen_compl.inter hD
    refine le_trans (measure_mono_ae (hL.mono fun ω h (hω : ENNReal.ofReal ε < M₂ ω Kᶜ) => ?_))
      (prob_limit hG inter_subset_right hloc hf₂ (Eventually.of_forall fun n =>
        (measure_mono fun ω (hω : ENNReal.ofReal ε < M n ω (Kᶜ ∩ D)) => hω.trans_le (measure_mono inter_subset_left)).trans (h3 n)))
    show ENNReal.ofReal ε < M₂ ω (Kᶜ ∩ D)
    exact hω.trans_le (by
      refine (measure_mono (t := (Kᶜ ∩ D) ∪ Dᶜ) fun z hz => (em (z ∈ D)).elim (fun h => Or.inl ⟨hz, h⟩) Or.inr).trans
        ((measure_union_le _ _).trans ?_)
      rw [h.1, add_zero])
  obtain ⟨ms, hms, H⟩ := P42.subseq_countable hF
  refine ⟨ms, hms, ?_⟩
  filter_upwards [H, ae_all_iff.2 hfin, hfin₂] with ω a1 a2 a3
  refine ⟨a2, a3, P99.tendsto_of_integrals fun i => ?_⟩
  have e : ∀ {m : Measure ℂ}, m univ < ⊤ → (finiteVersion m : Measure ℂ) = m := fun {m} h => by
    have : IsFiniteMeasure m := ⟨h⟩
    exact P99.finiteVersion_coe m
  simp only [e a3, fun n => e (a2 (ms n))]
  exact a1 i

end CriticalFK.P283
