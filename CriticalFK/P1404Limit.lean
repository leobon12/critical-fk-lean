import CriticalFK.P1404Shown
import CriticalFK.P1404Dead
import CriticalFK.P1311Estimate

/-! P1404: `P1299.Gap3` from the stability of the chart and from the vanishing mass of the charts with a dead sweep. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1404
open I01 P562 P564

section
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode} {bound j : ℕ}

/-- The error of one step is at most the mass of the charts which are not good. -/
theorem error_le (hc : c.Separable) (hs : Stable c) (hP : 0 < p.scale j) (hf : Measurable (p.finite j))
    (hl : p.law.map (p.finite j) = pairLaw (p.scale j)) [IsProbabilityMeasure p.law]
    {H : BlockAtoms c × (Fin c.blocks → BlockSeeds) → ℝ} (hH : Measurable H) (h01 : ∀ z, 0 ≤ H z ∧ H z ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) {G : RawChartKey c → ℝ} (hG : ∀ k, |G k| ≤ C) :
    |∫ z, G (finiteKey p c j z) * H ((finiteKey p c j z).1, blockTapes p c j z) ∂finiteChartMeasure p c bound j -
      ∫ z, G (finiteKey p c j z) * ∫ u, H ((finiteKey p c j z).1, u) ∂(Measure.pi fun _ : Fin c.blocks => blockSeedsLaw)
        ∂finiteChartMeasure p c bound j| ≤ C * (finiteChartMeasure p c bound j).real (goodSet p c j)ᶜ := by
  have : IsProbabilityMeasure seedLaw := P1302.seedLaw_prob
  have : IsProbabilityMeasure seedsLaw := P1302.seedsLaw_prob
  have : IsProbabilityMeasure blockSeedsLaw := by unfold blockSeedsLaw; infer_instance
  have : IsFiniteMeasure (finiteChartMeasure p c bound j) := chart_finite
  have hk : Measurable (finiteKey p c j) := finiteKey_measurable hf
  have ht : Measurable (blockTapes p c j) := blockTapes_measurable hf c
  have hW := goodSet_measurable (c := c) hf
  have : MeasurableSingletonClass (BlockAtoms c) := Pi.instMeasurableSingletonClass
  have : MeasurableSingletonClass (RawChartKey c) := Prod.instMeasurableSingletonClass
  have hgood := good_law (bound := bound) hc hs hP hf hl
  set π := Measure.pi fun _ : Fin c.blocks => blockSeedsLaw
  set μ := finiteChartMeasure p c bound j
  let Φ : RawChartKey c × (Fin c.blocks → BlockSeeds) → ℝ := fun q => G q.1 * H (q.1.1, q.2)
  have hGm : Measurable G := measurable_of_countable G
  have hΦ : Measurable Φ := (hGm.comp measurable_fst).mul
    (hH.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hH1 : ∀ q, |H q| ≤ 1 := fun q => abs_le.2 ⟨by linarith [(h01 q).1], (h01 q).2⟩
  have hΦC : ∀ q, ‖Φ q‖ ≤ C := fun q => by
    simp only [Φ, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hG _) (hH1 _) (abs_nonneg _) hC).trans (mul_one C).le
  let Ψ : RawChartKey c → ℝ := fun k => ∫ u, Φ (k,u) ∂π
  have hΨ : Measurable Ψ := measurable_of_countable Ψ
  have hΨC : ∀ k, ‖Ψ k‖ ≤ C := fun k =>
    (norm_integral_le_of_norm_le_const (.of_forall fun u => hΦC (k,u))).trans (by simp)
  have e2 : ∀ z, G (finiteKey p c j z) * ∫ u, H ((finiteKey p c j z).1, u) ∂π = Ψ (finiteKey p c j z) :=
    fun z => (integral_const_mul _ _).symm
  simp only [e2]
  have i1 : Integrable (fun z => Φ (finiteKey p c j z, blockTapes p c j z)) μ :=
    Integrable.of_bound (hΦ.comp (hk.prodMk ht)).aestronglyMeasurable C (.of_forall fun z => hΦC _)
  have i2 : Integrable (fun z => Ψ (finiteKey p c j z)) μ :=
    Integrable.of_bound (hΨ.comp hk).aestronglyMeasurable C (.of_forall fun z => hΨC _)
  have hW1 : ∫ z in goodSet p c j, Φ (finiteKey p c j z, blockTapes p c j z) ∂μ =
      ∫ z in goodSet p c j, Ψ (finiteKey p c j z) ∂μ := by
    have h1 := integral_map (μ := μ.restrict (goodSet p c j)) (hk.prodMk ht).aemeasurable
      (f := Φ) hΦ.aestronglyMeasurable
    have h2 := integral_map (μ := μ.restrict (goodSet p c j)) hk.aemeasurable (f := Ψ) hΨ.aestronglyMeasurable
    rw [← h1, ← h2, hgood]
    exact integral_prod _ (Integrable.of_bound hΦ.aestronglyMeasurable C (.of_forall hΦC))
  change |∫ z, Φ (finiteKey p c j z, blockTapes p c j z) ∂μ - _| ≤ _
  rw [← integral_add_compl hW i1, ← integral_add_compl hW i2, hW1, add_sub_add_left_eq_sub,
    ← integral_sub i1.integrableOn i2.integrableOn]
  refine norm_setIntegral_le_of_norm_le_const (μ := μ) (s := (goodSet p c j)ᶜ) (C := C)
    (f := fun z => Φ (finiteKey p c j z, blockTapes p c j z) - Ψ (finiteKey p c j z)) (measure_lt_top μ _) fun z _ => ?_
  have hint : Integrable (fun u => H ((finiteKey p c j z).1, u)) π :=
    Integrable.of_bound (hH.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (.of_forall fun u => hH1 _)
  have h3 : 0 ≤ ∫ u, H ((finiteKey p c j z).1, u) ∂π := integral_nonneg fun u => (h01 _).1
  have h4 : ∫ u, H ((finiteKey p c j z).1, u) ∂π ≤ 1 :=
    (integral_mono hint (integrable_const 1) fun u => (h01 _).2).trans (by simp)
  rw [← e2]
  simp only [Φ, ← mul_sub, Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul (hG _) (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) hC).trans (mul_one C).le <;>
    linarith [(h01 ((finiteKey p c j z).1, blockTapes p c j z)).1, (h01 ((finiteKey p c j z).1, blockTapes p c j z)).2]
end

/-- The task from the two facts. -/
theorem Gap3_from (h1 : StableAll) (h2 : DeadRare) : P1299.Gap3 := by
  intro Ω _ p F L hex c hc _ bound H hH h01
  have : IsProbabilityMeasure seedLaw := P1302.seedLaw_prob
  have : IsProbabilityMeasure seedsLaw := P1302.seedsLaw_prob
  have : IsProbabilityMeasure blockSeedsLaw := by unfold blockSeedsLaw; infer_instance
  have hj := hex.1.1.2.1
  have : IsProbabilityMeasure p.law := by
    have : IsProbabilityMeasure (pairLaw (p.scale 0)) := P659.pairLaw_probability P505.ring_law (hj 0).1
    refine ⟨?_⟩
    rw [← preimage_univ (f := p.finite 0), ← Measure.map_apply (hj 0).2.1 .univ, (hj 0).2.2, measure_univ]
  refine ⟨fun j a => ∫ u, H j (a,u) ∂(Measure.pi fun _ : Fin c.blocks => blockSeedsLaw), fun j a =>
    ⟨integral_nonneg fun u => (h01 _ _).1, ?_⟩, fun C G hG => ?_⟩
  · have hint : Integrable (fun u => H j (a, u)) (Measure.pi fun _ : Fin c.blocks => blockSeedsLaw) :=
      Integrable.of_bound ((hH j).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
        (.of_forall fun u => abs_le.2 ⟨by linarith [(h01 j (a,u)).1], (h01 j (a,u)).2⟩)
    exact (integral_mono hint (integrable_const 1) fun u => (h01 _ _).2).trans (by simp)
  have hb : ∀ j, (finiteChartMeasure p c bound j).real (goodSet p c j)ᶜ = (finiteChartMeasure p c bound j).real
      {z | ¬ P1302.LiveSweeps (finiteMosaicPieces (p.finite j z.1) (p.scale j) c.key.requests z.2)} := fun j => by
    have hE := P1115.event_measurable p c bound j (hj j).2.1
    have hbit : ∀ᵐ ω ∂p.law, (p.finite j ω).2.2.2 = false := by
      have h := P1311.start_bit (p.scale j)
      rw [← (hj j).2.2] at h
      exact ae_of_ae_map (hj j).2.1.aemeasurable h
    have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
    have h1 : ∀ᵐ z ∂finiteChartMeasure p c bound j, (p.finite j z.1).2.2.2 = false :=
      ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hbit)
    have h2 : ∀ᵐ z ∂finiteChartMeasure p c bound j, z ∈ finiteChartEvent p c bound j := ae_restrict_mem hE
    refine congrArg ENNReal.toReal (measure_congr ?_)
    filter_upwards [h1, h2] with z h1 h2
    exact propext ⟨fun h hl => h ⟨h2.2, hl, h1⟩, fun h hg => h hg.2.1⟩
  have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h2 Ω p F L hex c hc bound)
  refine squeeze_zero_norm (fun j => error_le hc (h1 c hc) (hj j).1 (hj j).2.1 (hj j).2.2 (hH j) (h01 j)
    (abs_nonneg C) fun k => (hG j k).trans (le_abs_self C)) ?_
  simp only [hb]
  simpa [Measure.real] using h0.const_mul |C|

/-- **`P1299.Gap3`.** -/
theorem Gap3_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1299.Gap3 :=
  Gap3_from stableAll (deadRare h1 h3)

end CriticalFK.P1404
#print axioms CriticalFK.P1404.Gap3_of
