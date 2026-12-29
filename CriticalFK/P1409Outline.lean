import CriticalFK.P522Plan
import CriticalFK.P569Measurable
import CriticalFK.P373Internal

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1409

/-- The sole geometric obligation after the existing scalar measurability lemmas. -/
def FiniteInternal : Prop :=
  ∀ (O : Window) (d : P02.Distance O), P02.IsLocalLengthMetric d →
    ∀ (U : Set O), IsOpen U → ∀ x y, S17.SameComponent U x y →
      P02.internalDistance d U x y < ∞

theorem Gap2_outline (hfinite : FiniteInternal) : P522.Gap2 := by
  intro Ω _ _ O W μ hμ E d v hE hd hlocal hv hcomp
  let : IsProbabilityMeasure μ := hμ
  refine ⟨P569.internal_aemeasurable μ hd hv.2.1 measurable_const measurable_const,
    P569.exit_aemeasurable μ hd hv.2.1
      (hv.2.1.measurableSet.diff hv.2.2.2.2.1.measurableSet) measurable_const,
    P569.exit_aemeasurable μ hd hv.2.1
      (hv.2.1.measurableSet.diff hv.2.2.2.2.1.measurableSet) measurable_const,
    (P569.certificate_measurable hE hv.1 v.p₀ v.p₁).aemeasurable, ?_⟩
  filter_upwards [hlocal] with ω hω
  refine ⟨?_, hfinite O (d ω) hω v.W hv.2.1 v.p₀ v.p₁ hcomp⟩
  apply lt_of_lt_of_le _ (P02.distance_le_internalDistance (d ω) hω _ _ _)
  exact bot_lt_iff_ne_bot.2 fun h => hv.2.2.2.2.2.2.2.2.1 (hω.metric.2.1 _ _ h)

end CriticalFK.P1409
