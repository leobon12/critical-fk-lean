import CriticalFK.P1302Plan
import CriticalFK.P1403
import CriticalFK.P1611
import CriticalFK.P1593
import CriticalFK.P1594
import CriticalFK.P1595Final
import CriticalFK.P1596
import CriticalFK.P1597Main
import CriticalFK.P1598

/-! The plan P1302 with all its pieces put in. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1302
open I01 P562

/-- Domination up to a small mass goes over to products with one probability law. -/
theorem prod_dominated {K U : Type*} [MeasurableSpace K] [MeasurableSpace U] (α R : Measure K) [SFinite α] [SFinite R] (π : Measure U) [IsProbabilityMeasure π]
    {ε C : ℝ≥0∞} (h : ∀ T, α T ≤ ε + C * R T) {V : Set (K × U)} (hV : MeasurableSet V) : (α.prod π) V ≤ ε + C * (R.prod π) V := by
  have hm := measurable_measure_prodMk_right (μ := R) hV
  rw [Measure.prod_apply_symm hV, Measure.prod_apply_symm hV, ← lintegral_const_mul _ hm]
  refine (lintegral_mono fun u => h _).trans (le_of_eq ?_)
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

/-- The records of the charts are dominated by the reference up to a small mass. -/
theorem records_dominated (t : CriticalFK.S48.TreeExists) (f : CriticalFK.S48.FanTheorem) (hB : I01.BlockReadoutBorel) {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (F : LocalReaders) (L : BlockLimits Ω) (hex : IsBlockExtraction p F L) (c : FiniteChartCode) (hc : c.Separable) (bound : ℕ) (hP : ∀ j, 1 < p.scale j)
    {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ j in atTop, ∀ V : Set (ChartRecord c), MeasurableSet V →
      actualRecordLaw p F c bound j V ≤ ENNReal.ofReal ε + C * completedRecordLaw c (p.scale j) (F j c) V := by
  obtain ⟨C, hC, h1⟩ := P1403.keys_dominated (P1593.Gap1_of t f) P1594.Gap2_of P1595.Gap3_of P1596.Gap4_of P1597.Gap5_of P1598.Gap6_of p F L hex c hc bound hP (half_pos hε)
  obtain ⟨δ, hδ, h2⟩ := P1611.freshKeys t f Ω p F L hex c hc bound
  refine ⟨C, hC, ?_⟩
  filter_upwards [h1, h2, hδ.eventually (gt_mem_nhds (half_pos hε))] with j g1 g2 g3 V hV
  have hfin : Measurable (p.finite j) := (hex.1.1.2.1 j).2.1
  have := blockSeedsLaw_probability
  have : IsProbabilityMeasure (completedReferenceLaw c (p.scale j)) := P1297.completedReference_probability c _
  have : IsProbabilityMeasure p.law := hex.1.1.2.2.1.1
  have : IsFiniteMeasure (finiteChartMeasure p c bound j) := P1404.chart_finite
  have hk : Measurable (finiteKey p c j) := P564.finiteKey_measurable hfin
  have hj : Measurable fun z => (finiteKey p c j z, P564.blockTapes p c j z) := hk.prodMk (P564.blockTapes_measurable hfin c)
  have hrec := P562.recordOf_measurable hB c (p.scale j) (F j c) (hex.2.1.1 j c)
  set V' : Set (RawChartKey c × (Fin c.blocks → BlockSeeds)) := recordOf c (p.scale j) (F j c) ⁻¹' V
  have hV' : MeasurableSet V' := hrec hV
  have e1 : actualRecordLaw p F c bound j V = ((finiteChartMeasure p c bound j).map fun z => (finiteKey p c j z, P564.blockTapes p c j z)) V' := by
    rw [Measure.map_apply hj hV']
    exact Measure.map_apply (hrec.comp hj) hV
  have e2 : completedRecordLaw c (p.scale j) (F j c) V = ((completedReferenceLaw c (p.scale j)).prod (Measure.pi fun _ : Fin c.blocks => blockSeedsLaw)) V' :=
    Measure.map_apply hrec hV
  set A := (finiteChartMeasure p c bound j).map fun z => (finiteKey p c j z, P564.blockTapes p c j z)
  set κ := (finiteChartMeasure p c bound j).map (finiteKey p c j)
  set ν := Measure.pi fun _ : Fin c.blocks => blockSeedsLaw
  have g4 : |A.real V' - (κ.prod ν).real V'| ≤ δ j := g2 V' hV'
  have g5 : A V' ≤ ENNReal.ofReal (ε/2) + (κ.prod ν) V' := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top A V'), ← ENNReal.ofReal_toReal (measure_ne_top (κ.prod ν) V'), ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have := (abs_le.1 g4).2
    change A.real V' ≤ ε/2 + (κ.prod ν).real V'
    linarith
  have g6 := prod_dominated κ (completedReferenceLaw c (p.scale j)) ν (fun T => (Measure.map_apply hk (to_countable T).measurableSet).le.trans (g1 T)) hV'
  rw [e1, e2]
  calc _ ≤ _ := g5.trans (add_le_add le_rfl g6)
    _ = _ := by rw [← add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- **`P563.Gap6`.** -/
theorem Gap6_of
    (h1 : CriticalFK.S48.TreeExists)
    (h2 : CriticalFK.S48.FanTheorem)
    (h3 : CriticalFK.I01.BlockReadoutBorel) :
    CriticalFK.P563.Gap6 := by
  intro Ω _ p F L hex c hc bound N hN hP ε hε
  obtain ⟨C, hC, h⟩ := records_dominated h1 h2 h3 p F L hex c hc bound hP (half_pos hε)
  obtain ⟨m, hm⟩ := exists_level (half_pos hε) hC (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hC⟩ : ENNReal.ofReal (ε/2) + C ≠ ∞)
  refine ⟨m, ?_⟩
  filter_upwards [h] with j hj
  have : IsProbabilityMeasure (completedRecordLaw c (p.scale j) (F j c)) := P562.completedRecordLaw_probability h3 c hc (p.scale j) (hP j) (F j c) (hex.2.1.1 j c)
  have hu := hj univ .univ
  rw [measure_univ (μ := completedRecordLaw c (p.scale j) (F j c)), mul_one] at hu
  refine (tail_of_dominated _ _ m hu hj).trans ?_
  calc _ ≤ ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end CriticalFK.P1302
#print axioms CriticalFK.P1302.Gap6_of
