import CriticalFK.P1189Rare
import CriticalFK.P1189Key
import CriticalFK.P564Plan
import CriticalFK.P1302Sizes
import CriticalFK.P1115

/-! P1189: `P564.Gap1`, typical keys. Off an event of small probability no ring word of the map has a prefix with a balance
above `log P √N` (`N` = length of the ring); there almost every sample is quiet from some size on. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1189
open I01

/-- The allowed discrepancy is much larger than `log P √(P log P)`. -/
theorem size_ev : ∀ᶠ P : ℝ in atTop, 2 * (Real.log P * √(P * Real.log P)) ≤ P ^ (3/4 : ℝ) := by
  have h1 := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/8 by norm_num)).bound (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [h1, eventually_ge_atTop 1] with P h1 hP
  have hP0 : 0 < P := by linarith
  have hl : 0 ≤ Real.log P := Real.log_nonneg hP
  have hp : 0 < P ^ (1/8 : ℝ) := Real.rpow_pos_of_pos hP0 _
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg hp.le] at h1
  have h2 : √(P * Real.log P) ≤ P ^ (9/16 : ℝ) := by
    rw [Real.sqrt_le_left (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hP0.le,
      show (9/16 : ℝ) * (2:ℕ) = 1 + 1/8 by norm_num, Real.rpow_add hP0, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (by linarith) hP0.le
  calc 2 * (Real.log P * √(P * Real.log P)) ≤ 2 * (1/2 * P ^ (1/8 : ℝ) * P ^ (9/16 : ℝ)) := by gcongr
    _ = P ^ (11/16 : ℝ) := by
      rw [show (11/16 : ℝ) = 1/8 + 9/16 by norm_num, Real.rpow_add hP0]; ring
    _ ≤ P ^ (3/4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP (by norm_num)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- At a tame sample all sizes at which it is not wild are quiet, from some size on. -/
theorem Tame.quiet (g : Tame p ω) (q : MosaicRequests) :
    ∀ᶠ j in atTop, ¬ Wild (p.scale j) (p.finite j ω) → Quiet q (p.scale j ^ (3/4 : ℝ)) (p.finite j ω) := by
  choose C hC using fun r : MosaicRequest => g.mosaic r.address
  obtain ⟨B, hB⟩ := (q.toFinset.image C).bddAbove
  filter_upwards [(eventually_all_finset q.toFinset).mpr fun r _ => hC r, g.scale.eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp g.scale).eventually_ge_atTop (2 * B), g.scale.eventually size_ev] with j h1 h2 h3 h4 hw
  have hP : 0 < p.scale j := by linarith
  simp only [Wild, not_or, not_not, not_lt] at hw
  refine quiet_of (Real.log_pos h2) hw.1 hw.2.2 hw.2.1 (fun r hr e he => ?_) h4
  have h5 := h1 r (List.mem_toFinset.mpr hr) e he
  have h6 : C r ≤ B := hB (Finset.mem_coe.mpr (Finset.mem_image_of_mem C (List.mem_toFinset.mpr hr)))
  have h3' : 2 * B ≤ Real.log (p.scale j) := h3
  calc 2 * (stepSize e.step : ℝ) ≤ 2 * (C r * p.scale j) := by linarith
    _ ≤ 2 * (B * p.scale j) := by gcongr
    _ = p.scale j * (2 * B) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3' hP.le

/-- **Typical keys carry almost all mass.** -/
theorem Gap1_of : CriticalFK.P564.Gap1 := by
  intro Ω _ p F L hex c hc bound
  have hp : IsMarkedPrimaryExtraction p := hex.1
  have hfin : ∀ j, Measurable (p.finite j) := fun j => (hp.1.2.1 j).2.1
  have hmap : ∀ j, p.law.map (p.finite j) = pairLaw (p.scale j) := fun j => (hp.1.2.1 j).2.2
  have : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  set M : Set MosaicMarks := {m | boundedChartMarks c bound m} with hM
  have hMfin := P1302.boundedMarks_finite c bound
  have hbox : MeasurableSet ((univ : Set Ω) ×ˢ M) :=
    MeasurableSet.univ.prod (P551.boundedChartMarks_measurable c bound)
  set μ := (p.law.prod mosaicMarkLaw).restrict (univ ×ˢ M) with hμ
  have hμfin : IsFiniteMeasure μ := ⟨by
    rw [hμ, Measure.restrict_apply_univ, Measure.prod_prod, measure_univ, one_mul]; exact hMfin⟩
  -- the unusual samples
  let W : ℕ → Set Ω := fun j => p.finite j ⁻¹' toMeasurable (pairLaw (p.scale j)) {x | Wild (p.scale j) x}
  have hWm : ∀ j, MeasurableSet (W j) := fun j => hfin j (measurableSet_toMeasurable _ _)
  have hW : Tendsto (fun j => μ (W j ×ˢ univ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => pairLaw (p.scale j) {x | Wild (p.scale j) x} * mosaicMarkLaw M) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const (wild_tendsto.comp hp.1.1) (.inr hMfin.ne)
    refine h1.congr fun j => ?_
    rw [hμ, Measure.restrict_apply' hbox, prod_inter_prod, inter_univ, univ_inter, Measure.prod_prod,
      ← Measure.map_apply (hfin j) (measurableSet_toMeasurable _ _), hmap, measure_toMeasurable]
  -- the other samples with a bad key
  let A : ℕ → Set (Ω × MosaicMarks) := fun j =>
    finiteChartEvent p c bound j ∩ {z | ¬ KeyTypical c (p.scale j) (finiteKey p c j z)}
  have hE : ∀ j, MeasurableSet (finiteChartEvent p c bound j) := fun j => P1115.event_measurable p c bound j (hfin j)
  have : MeasurableSingletonClass (BlockAtoms c) := Pi.instMeasurableSingletonClass
  have : MeasurableSingletonClass (RawChartKey c) := Prod.instMeasurableSingletonClass
  have : DiscreteMeasurableSpace (RawChartKey c) := MeasurableSingletonClass.toDiscreteMeasurableSpace
  have hAm : ∀ j, MeasurableSet (A j) := fun j => (hE j).inter
    (P564.finiteKey_measurable (hfin j) (MeasurableSet.of_discrete (s := {k | ¬ KeyTypical c (p.scale j) k})))
  have hA : Tendsto (fun j => μ (A j \ W j ×ˢ univ)) atTop (𝓝 0) := by
    have h1 : ∀ᵐ z ∂μ, ∀ᶠ j in atTop, z ∈ A j \ W j ×ˢ univ ↔ z ∈ (∅ : Set (Ω × MosaicMarks)) := by
      refine ae_restrict_of_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (tame_ae hp)] with z hz
      filter_upwards [hz.quiet (mosaicRequests c.key.requests)] with j hj
      refine iff_of_false (fun h => h.1.2 (typical_of_quiet hc h.1.1.2 (hj fun hw => h.2 ⟨?_, trivial⟩))) (notMem_empty z)
      exact subset_toMeasurable _ _ hw
    simpa using tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty
      (fun j => (hAm j).diff ((hWm j).prod MeasurableSet.univ)) h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hA.add hW) (fun _ => zero_le) fun j => ?_
  have hsub : A j ⊆ univ ×ˢ M := fun z hz => ⟨trivial, hz.1.1⟩
  calc finiteChartMeasure p c bound j {z | ¬ KeyTypical c (p.scale j) (finiteKey p c j z)} = (p.law.prod mosaicMarkLaw) (A j) := by
        rw [finiteChartMeasure, Measure.restrict_apply' (hE j), inter_comm]
    _ = μ (A j) := by rw [hμ, Measure.restrict_apply' hbox, inter_eq_left.mpr hsub]
    _ ≤ μ (A j \ W j ×ˢ univ) + μ (W j ×ˢ univ) :=
        (measure_mono (by rw [sdiff_union_self]; exact subset_union_left)).trans (measure_union_le _ _)

end CriticalFK.P1189
#print axioms CriticalFK.P1189.Gap1_of
