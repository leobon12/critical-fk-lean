import CriticalFK.P266Rules
import CriticalFK.P266Scaling
import CriticalFK.T11
import CriticalFK.P266Setup

/-! P266: the italic remark after (1.7), without hypotheses. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P266

theorem theorem_1_1 : ST4.T1_1_final := T11.assembled Setup.setup_all

/-- The two choices of the critical law agree. -/
theorem pcrit_eq : ST2.Pcrit = ST4.criticalLaw := by
  have h := theorem_1_1.1.1.1
  exact h.unique_limit _ (Classical.epsilon_spec (p := fun P => ST2.ConvergesInLaw ST2.subcriticalLaw P)
    ⟨_, h.convergence⟩)

theorem limit_law : S01.P2_6 ∧ S01.L2_8 := by
  have s0 : ST2.SubcriticalSetupAll := Setup.setup_all
  have e1 : S01.E2_1 := P35.critical_measure
  have l5 : S01.L2_5 := P47.L2_5_of e1
  have e5 : S01.E2_5 := P47.E2_5_of l5
  have h6 : S01.P2_6 := P49.P2_6_factored_of s0 F12.L2_3_of l5 e5
    (P49.U2_4_Scalar_of e5 P43.U2_1_Lateral_of l5) P48.U2_4_Pullback_of
  have l2 : S01.L2_2 := P46.compact_chart_local_limits
  exact ⟨h6, P51.L2_8_of P35.translated_slab_ac (P52.U2_5_DerivativeCylinder_of l2 P05.U2_1_Ceiling_proved)
    (P52.U2_5_NullSets_of l2) e1 e5 F12.E2_3_of⟩

theorem compatibility : ST4.DGNormalizationCompatibility := by
  intro ξ D D' hD hD' c hc hs
  have ht : ST4.TargetAll := theorem_1_1.1.2.2.2.2.2.1
  have hT := ht ξ D hD
  have hT' := ht ξ D' hD'
  have hae : ∀ᵐ s ∂(ST4.criticalLaw : Measure ST2.State),
      ST4.criticalMetric D' s.1 = ST4.rescaleMetric c (ST4.criticalMetric D) s.1 := by
    have h1 := hT.1; have h2 := hT'.1
    rw [← pcrit_eq] at h1 h2 ⊢
    exact metric_scale limit_law.1 limit_law.2 hD hD' hc hs h1 h2
  refine ⟨hae, fun a ha => ?_⟩
  obtain ⟨g1, g2, g3⟩ := remark_scaling ξ D hD a ha c hc
  refine ⟨g1, ⟨hT'.2.1, ?_⟩, g3⟩
  have he : ST4.targetLaw (ST4.criticalMetric D') = ST4.targetLaw (ST4.rescaleMetric c (ST4.criticalMetric D)) := by
    apply Subtype.ext
    change (ST4.targetLaw (ST4.criticalMetric D') : Measure ST3.JointWithMesh) =
      (ST4.targetLaw (ST4.rescaleMetric c (ST4.criticalMetric D)) : Measure ST3.JointWithMesh)
    rw [ST4.targetLaw_exact_of _ hT'.2.1, ST4.targetLaw_exact_of _ g2.1]
    apply Measure.map_congr
    have hd : ∀ᵐ s ∂(ST4.decoratedLaw : Measure ST4.DecoratedSample),
        ST4.criticalMetric D' s.1.1 = ST4.rescaleMetric c (ST4.criticalMetric D) s.1.1 :=
      Measure.quasiMeasurePreserving_fst.ae hae
    filter_upwards [hd] with s h
    unfold ST4.targetValue
    rw [h]
  rw [he]; exact g2.2

theorem MetricNormalizationRemark_of : CriticalFK.ST4.MetricNormalizationRemark :=
  ⟨compatibility, remark_scaling⟩

#print axioms FiniteSetup_of
#print axioms MetricNormalizationRemark_of
end CriticalFK.P266
