import CriticalFK.P492SplitArea
import CriticalFK.P492Chain

/-! The measurable masses of a countable generation, and finite mass approximation. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P492
open S48
variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}

instance loopDisk_finite (y : LoopDisk) : IsFiniteMeasure y.area := by
  unfold LoopDisk.area
  infer_instance

theorem measurable_totalArea : Measurable LoopDisk.totalArea := by
  exact ((Measure.measurable_coe MeasurableSet.univ).comp
    (measurable_subtype_coe.comp (measurable_fst.fst.snd.fst))).ennreal_toReal

theorem measurable_mass (hT : IsDiskTree T) {d : ℕ} (a : Addr d) : Measurable (mass T a) :=
  ((measurable_scale hT a).pow_const 2).mul
    (measurable_totalArea.comp (hT.2.1.comp (measurable_node hT a)))

theorem mass_nonneg {d : ℕ} (a : Addr d) (ω : Ω) : 0 ≤ mass T a ω :=
  mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg

theorem cellMeasure_univ {d : ℕ} (a : Addr d) (ω : Ω) :
    cellMeasure T a ω univ = ENNReal.ofReal (mass T a ω) := by
  rw [cellMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_chart T a ω) MeasurableSet.univ]
  simp only [preimage_univ, mass, LoopDisk.totalArea, ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem generation_mass {d : ℕ} {ω : Ω} (h : Her T d ω) :
    ∑' a : Addr d, ENNReal.ofReal (mass T a ω) = ENNReal.ofReal (T.disk ω).totalArea := by
  rw [LoopDisk.totalArea, ENNReal.ofReal_toReal (measure_ne_top (T.disk ω).area univ)]
  change _ = (T.disk ω).area univ
  rw [generation_area h, Measure.sum_apply _ MeasurableSet.univ]
  simp only [cellMeasure_univ]

theorem uniformMass_measurable (hT : IsDiskTree T) {d : ℕ} (a : Addr d) (N : ℕ) (η : ℝ) :
    MeasurableSet {ω | UniformMass T a N η ω} := by
  unfold UniformMass
  simp only [setOf_forall]
  apply MeasurableSet.iInter fun k => ?_
  apply MeasurableSet.iInter fun p => ?_
  apply MeasurableSet.iInter fun V => ?_
  apply MeasurableSet.iInter fun _ => ?_
  have hc := chain_measurable hT (radius N) a k p
  have hv : MeasurableSet {ω | |(V : ℝ) * areaUnit p - (T.disk (node T a ω)).totalArea| < radius N} :=
    measurableSet_lt ((measurable_const.sub
    (measurable_totalArea.comp (hT.2.1.comp (measurable_node hT a)))).abs) measurable_const
  have hw : MeasurableSet {ω | |(V : ℝ) * areaUnit k - mass T a ω| < η} :=
    measurableSet_lt ((measurable_const.sub (measurable_mass hT a)).abs) measurable_const
  convert hc.compl.union (hv.compl.union hw) using 1
  ext ω
  simp only [mem_setOf_eq, mem_union, mem_compl_iff, imp_iff_not_or]

theorem finite_mass {d : ℕ} {ω : Ω} (hG : Her T d ω) {η : ℝ} (hη : 0 < η) :
    ∃ J : Finset (Addr d), (∀ a ∈ J, active T a ω) ∧
      (T.disk ω).totalArea - η < ∑ a ∈ J, mass T a ω := by
  have hsum := generation_mass hG
  by_cases hsmall : (T.disk ω).totalArea < η
  · exact ⟨∅, by simp, by simpa using sub_neg.mpr hsmall⟩
  have hA : 0 < (T.disk ω).totalArea := hη.trans_le (le_of_not_gt hsmall)
  have hlt : ENNReal.ofReal ((T.disk ω).totalArea - η) < ENNReal.ofReal (T.disk ω).totalArea :=
    (ENNReal.ofReal_lt_ofReal_iff hA).2 (by linarith)
  rw [← hsum, ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at hlt
  obtain ⟨I, hI⟩ := hlt
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => mass_nonneg a ω)] at hI
  have hreal := ENNReal.ofReal_lt_ofReal_iff'.1 hI
  refine ⟨I.filter (fun a => active T a ω), ?_, ?_⟩
  · intro a ha; exact (Finset.mem_filter.1 ha).2
  · have he : ∑ a ∈ I.filter (fun a => active T a ω), mass T a ω = ∑ a ∈ I, mass T a ω := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a ha hnot
      have hn : ¬ active T a ω := by simpa [ha] using hnot
      have hs : scale T a ω = 0 := le_antisymm
        (le_of_not_gt (mt (scale_pos_iff T a ω).1 hn)) (scale_nonneg T a ω)
      simp [mass, hs]
    rw [he]
    exact hreal.1

theorem her_node {d : ℕ} {ω : Ω} (hG : Her T d ω) (a : Addr d) :
    StepGeometry (T.step (node T a ω)) := by
  induction d generalizing ω with
  | zero => exact hG
  | succ d ih => exact ih (hG.2 a.1) a.2

theorem cellMeasure_cover {d : ℕ} {ω : Ω} (hG : Her T d ω) (a : Addr d)
    {S : Set ℂ} (hS : MeasurableSet S) (hc : chart T a ω '' Metric.closedBall 0 1 ⊆ S) :
    cellMeasure T a ω S = ENNReal.ofReal (mass T a ω) := by
  rw [← cellMeasure_univ a ω]
  unfold cellMeasure
  simp only [Measure.smul_apply, smul_eq_mul]
  congr 1
  rw [Measure.map_apply (measurable_chart T a ω) hS,
    Measure.map_apply (measurable_chart T a ω) MeasurableSet.univ]
  apply measure_congr
  filter_upwards [ae_iff.2 (her_node hG a).1.2.2.1] with z hz
  exact propext (iff_of_true (hc ⟨z, Metric.ball_subset_closedBall hz, rfl⟩) (mem_univ _))

theorem finite_cell_mass_le {d : ℕ} {ω : Ω} (hG : Her T d ω) (J : Finset (Addr d))
    {S : Set ST3.Sphere} (hS : MeasurableSet S)
    (hc : ∀ a ∈ J, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, OnePoint.some (chart T a ω z) ∈ S) :
    ENNReal.ofReal (∑ a ∈ J, mass T a ω) ≤ ((T.disk ω).area.map OnePoint.some) S := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => mass_nonneg a ω),
    Measure.map_apply OnePoint.continuous_coe.measurable hS, generation_area hG,
    Measure.sum_apply _ (OnePoint.continuous_coe.measurable hS)]
  calc
    _ = ∑ a ∈ J, cellMeasure T a ω (OnePoint.some ⁻¹' S) := by
      apply Finset.sum_congr rfl
      intro a ha
      symm
      apply cellMeasure_cover hG a (OnePoint.continuous_coe.measurable hS)
      rintro _ ⟨z, hz, rfl⟩
      exact hc a ha z hz
    _ ≤ _ := ENNReal.sum_le_tsum J

#print axioms finite_mass
#print axioms finite_cell_mass_le
end CriticalFK.P492
