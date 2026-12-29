import CriticalFK.S13StatementsArea
import CriticalFK.P307

/-! P445: weighting by the known residual area and substituting the ancestor
volumes keeps the kernel (U7.4-volume, p. 127). No hypotheses. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CriticalFK.P445

theorem measurable_d : Measurable (fun z : ℝ × ℝ => S03.d z.1 z.2) := by
  unfold S03.d
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    (by fun_prop) measurable_const

theorem measurable_weight {B : Type*} [MeasurableSpace B] {p a : B → ℝ}
    (hp : Measurable p) (ha : Measurable a) :
    Measurable (fun b => S13.residualAreaWeight (p b) (a b)) :=
  (measurable_d.comp (hp.prodMk (measurable_const.sub ha))).ennreal_ofReal

theorem U7_4_volume_of : CriticalFK.S13.U7_4_volume := by
  intro B Y U _ _ _ ρ _ K _ K' _ p a tau hp ha ht hK
  have hw := measurable_weight hp ha
  have e : ρ ⊗ₘ K = ρ ⊗ₘ K'.comap tau ht :=
    Measure.compProd_congr (by filter_upwards [hK] with b hb; simpa using hb)
  have f : (ρ ⊗ₘ K).withDensity (fun z => S13.residualAreaWeight (p z.1) (a z.1)) =
      ρ.withDensity (fun b => S13.residualAreaWeight (p b) (a b)) ⊗ₘ K'.comap tau ht := by
    rw [e, Measure.withDensity_compProd hw]
  rw [S13.exactAreaVersion, f]
  exact P307.map_compProd_comap _ K' ht

end CriticalFK.P445
