import CriticalFK.P1300Plan
import CriticalFK.P1404Limit

/-! P1611: `P1300.Gap7`, fresh tapes given the key. On the good charts the raw key and the private tapes
are exactly independent (`P1404.good_law`); the error is the mass of the charts which are not good. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1611
open I01 P562 P564 P1404

section
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode} {bound j : ℕ}

/-- One step: the joint law of key and tapes against the product, uniformly over all Borel sets. -/
theorem error_le (hc : c.Separable) (hs : Stable c) (hP : 0 < p.scale j) (hf : Measurable (p.finite j))
    (hl : p.law.map (p.finite j) = pairLaw (p.scale j)) [IsProbabilityMeasure p.law]
    {B : Set (RawChartKey c × (Fin c.blocks → BlockSeeds))} (hB : MeasurableSet B) :
    |((finiteChartMeasure p c bound j).map fun z => (finiteKey p c j z, blockTapes p c j z)).real B -
      (((finiteChartMeasure p c bound j).map (finiteKey p c j)).prod
        (Measure.pi fun _ : Fin c.blocks => blockSeedsLaw)).real B| ≤
      (finiteChartMeasure p c bound j).real (goodSet p c j)ᶜ := by
  have : IsProbabilityMeasure seedLaw := P1302.seedLaw_prob
  have : IsProbabilityMeasure seedsLaw := P1302.seedsLaw_prob
  have : IsProbabilityMeasure blockSeedsLaw := by unfold blockSeedsLaw; infer_instance
  have : IsFiniteMeasure (finiteChartMeasure p c bound j) := chart_finite
  have hk : Measurable (finiteKey p c j) := finiteKey_measurable hf
  have ht : Measurable (blockTapes p c j) := blockTapes_measurable hf c
  have hW := goodSet_measurable (c := c) hf
  have hgood := good_law (bound := bound) hc hs hP hf hl
  set π := Measure.pi fun _ : Fin c.blocks => blockSeedsLaw
  set μ := finiteChartMeasure p c bound j
  set W := goodSet p c j
  have e : μ = μ.restrict W + μ.restrict Wᶜ := (Measure.restrict_add_restrict_compl hW).symm
  have e1 : μ.map (fun z => (finiteKey p c j z, blockTapes p c j z)) =
      ((μ.restrict W).map (finiteKey p c j)).prod π +
        (μ.restrict Wᶜ).map (fun z => (finiteKey p c j z, blockTapes p c j z)) := by
    rw [← hgood, ← Measure.map_add _ _ (hk.prodMk ht), ← e]
  have e2 : (μ.map (finiteKey p c j)).prod π =
      ((μ.restrict W).map (finiteKey p c j)).prod π + ((μ.restrict Wᶜ).map (finiteKey p c j)).prod π := by
    rw [← Measure.add_prod, ← Measure.map_add _ _ hk, ← e]
  have b1 : ((μ.restrict Wᶜ).map (fun z => (finiteKey p c j z, blockTapes p c j z))).real B ≤ μ.real Wᶜ := by
    refine (measureReal_mono (subset_univ B)).trans (le_of_eq ?_)
    rw [Measure.real, Measure.map_apply (hk.prodMk ht) .univ, preimage_univ, Measure.restrict_apply_univ]
    rfl
  have b2 : (((μ.restrict Wᶜ).map (finiteKey p c j)).prod π).real B ≤ μ.real Wᶜ := by
    refine (measureReal_mono (subset_univ B)).trans (le_of_eq ?_)
    rw [Measure.real, ← univ_prod_univ, Measure.prod_prod, measure_univ (μ := π), mul_one,
      Measure.map_apply hk .univ, preimage_univ, Measure.restrict_apply_univ]
    rfl
  rw [e1, e2, measureReal_add_apply, measureReal_add_apply, add_sub_add_left_eq_sub]
  exact abs_sub_le_iff.2 ⟨by linarith [measureReal_nonneg (μ := ((μ.restrict Wᶜ).map (finiteKey p c j)).prod π) (s := B)],
    by linarith [measureReal_nonneg (μ := (μ.restrict Wᶜ).map (fun z => (finiteKey p c j z, blockTapes p c j z))) (s := B)]⟩

/-- Outside of the good charts there are only charts with a dead sweep, up to a null set. -/
theorem bad_eq (hf : Measurable (p.finite j)) (hl : p.law.map (p.finite j) = pairLaw (p.scale j)) :
    (finiteChartMeasure p c bound j).real (goodSet p c j)ᶜ = (finiteChartMeasure p c bound j).real
      {z | ¬ P1302.LiveSweeps (finiteMosaicPieces (p.finite j z.1) (p.scale j) c.key.requests z.2)} := by
  have : IsProbabilityMeasure seedLaw := P1302.seedLaw_prob
  have : IsProbabilityMeasure seedsLaw := P1302.seedsLaw_prob
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hE := P1115.event_measurable p c bound j hf
  have hbit : ∀ᵐ ω ∂p.law, (p.finite j ω).2.2.2 = false := by
    have h := P1311.start_bit (p.scale j)
    rw [← hl] at h
    exact ae_of_ae_map hf.aemeasurable h
  have h1 : ∀ᵐ z ∂finiteChartMeasure p c bound j, (p.finite j z.1).2.2.2 = false :=
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hbit)
  have h2 : ∀ᵐ z ∂finiteChartMeasure p c bound j, z ∈ finiteChartEvent p c bound j := ae_restrict_mem hE
  refine congrArg ENNReal.toReal (measure_congr ?_)
  filter_upwards [h1, h2] with z h1 h2
  exact propext ⟨fun h hl => h ⟨h2.2, hl, h1⟩, fun h hg => h hg.2.1⟩
end

/-- The statement for the readers which stand in `I01`. -/
theorem freshKeys (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : P1300.FreshKeys := by
  intro Ω _ p F L hex c hc bound
  have hj := hex.1.1.2.1
  have : IsProbabilityMeasure seedLaw := P1302.seedLaw_prob
  have : IsProbabilityMeasure seedsLaw := P1302.seedsLaw_prob
  have : IsProbabilityMeasure p.law := by
    have : IsProbabilityMeasure (pairLaw (p.scale 0)) := P659.pairLaw_probability P505.ring_law (hj 0).1
    refine ⟨?_⟩
    rw [← preimage_univ (f := p.finite 0), ← Measure.map_apply (hj 0).2.1 .univ, (hj 0).2.2, measure_univ]
  refine ⟨fun j => (finiteChartMeasure p c bound j).real (goodSet p c j)ᶜ, ?_, .of_forall fun j B hB => ?_⟩
  · simp only [fun j => bad_eq (c := c) (bound := bound) (hj j).2.1 (hj j).2.2]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (deadRare h1 h3 Ω p F L hex c hc bound)
  · exact error_le hc (stableAll c hc) (hj j).1 (hj j).2.1 (hj j).2.2 hB

/-- **`P1300.Gap7`.** -/
theorem Gap7_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1300.Gap7 := by
  have h : P1300.FreshKeysAt P1300.At.now := P1300.fresh_now ▸ freshKeys h1 h3
  rw [← P1300.installed] at h
  exact h

end CriticalFK.P1611
#print axioms CriticalFK.P1611.Gap7_of
