import CriticalFK.P1785Borel
import CriticalFK.P967Disks
import CriticalFK.P505

/-! P1785: `P887.Gap8`. For two blocks of one local type on any two extractions, the observation (payload and entry modes)
determines the shape of the root of every continuation. Each record satisfies, for every entry, the relation `Rec` between
payload, mode and root, and two roots with this relation to one payload and one mode have one shape (`Rec.unique`).
Paper pp. 121-123. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1785
open I01 P559
open P887 (BlockRecord recordAt recordLaw)

/-- **Every record of a block, in all units.** -/
theorem record_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω]
    {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} (hp : IsBlockExtraction p F L) {c : FiniteChartCode}
    (hc : c.Separable) (b : Fin c.blocks) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ w ∂recordLaw p L c b r, ∀ i, Rec (term c b i) i w.1.1 (w.1.2 i) (w.2 i) := by
  have hm := P1289.FiniteReaders_of P967.readout_borel P967.cut_borel P505.FiniteFanRealization_of Ω p F L hp c hc
  refine ae_all_iff.2 fun i => (Measure.ae_sum_iff).2 fun bound => ?_
  have := (hp.2.2.2.2.2 c bound).2.1
  have hcut := hp.2.2.2.2.1 c
  have hraw : Measurable (rawAt L c b) := by
    refine ((hp.2.2.2.1 c b).snd.prodMk ?_).prodMk ?_ <;> fun_prop
  let κ : BlockRecord → BlockRecord := fun w =>
    ((convertPayload r w.1.1, fun i => normalMode (w.1.2 i)), fun i => convertTree r (normalTree (w.1.2 i) (w.2 i)))
  have hκ : Measurable κ := by
    have he : ∀ i, Measurable fun w : BlockRecord => w.1.2 i := fun i => by fun_prop
    have hT : ∀ i, Measurable fun w : BlockRecord => w.2 i := fun i => by fun_prop
    refine (((P597.measurable_convertPayload r hr).comp measurable_fst.fst).prodMk
      (measurable_pi_iff.2 fun i => P599.normalMode_measurable.comp (he i))).prodMk (measurable_pi_iff.2 fun i => ?_)
    exact (P597.measurable_convertTree r hr).comp (P599.normalTree_measurable.comp ((he i).prodMk (hT i)))
  have e : (limitChartMeasure p c bound).map (recordAt L c b r) = ((limitChartMeasure p c bound).map (rawAt L c b)).map κ :=
    (Measure.map_map hκ hraw).symm
  rw [e]
  refine P615.ae_map_good hκ (measurable_raw (term c b i) i) ?_ fun w hw => (rec_of_raw hw).convert hr
  exact (ae_map_iff hraw.aemeasurable (measurable_raw _ i)).2 ((ae_allCharts p c _).1 (raw_ae h1 h3 hp hm i) bound)

/-- **The shapes of the roots of two twin blocks agree.** -/
theorem Gap8_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P887.Gap8 := by
  intro Ω Ω' _ _ p q F G L N hp hq c c' hc hc' b b' hs r s hr hs' ρ _ a1 a2 ho
  have k1 := ae_of_ae_map measurable_fst.aemeasurable (a1.ae_le (record_ae h1 h3 hp hc b hr))
  have k2 := ae_of_ae_map measurable_snd.aemeasurable (a2.ae_le (record_ae h1 h3 hq hc' b' hs'))
  have ht : ∀ i, term c b i = term c' b' i := fun i => by
    have := hs.2.2.2.2.2.1
    simp only at this
    unfold term; rw [this]
  filter_upwards [k1, k2, ho] with v h h' e i
  have h := h i
  rw [e, ht i] at h
  exact h.unique (h' i)

end CriticalFK.P1785

#print axioms CriticalFK.P1785.Gap8_of
