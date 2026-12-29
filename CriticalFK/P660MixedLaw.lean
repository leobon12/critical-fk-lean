import CriticalFK.P660Cell
import CriticalFK.P660Length
import CriticalFK.P659

/-! P660: the law of the code of the mixed pair with seeds is a mixture over the two perimeters. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P660
open P191 S48 S03

theorem normalized_smul_sum {E I : Type} [MeasurableSpace E] [MeasurableSpace I] [Countable I] [DiscreteMeasurableSpace I]
    (c : I → ℝ≥0∞) (D : I → Measure E) (hD : ∀ i, IsProbabilityMeasure (D i)) :
    S09.normalizedFinite (Measure.sum fun i => c i • D i) = (S09.normalizedFinite (Measure.sum fun i => c i • Measure.dirac i)).bind D := by
  have h0 : (Measure.sum fun i => c i • Measure.dirac i).bind D = Measure.sum fun i => c i • D i := by
    ext A hA
    rw [Measure.bind_apply hA (Measurable.of_discrete).aemeasurable, lintegral_sum_measure, Measure.sum_apply _ hA]
    refine tsum_congr fun i => ?_
    rw [lintegral_smul_measure, lintegral_dirac, Measure.smul_apply]
  have h1 : (Measure.sum fun i => c i • Measure.dirac i) univ = (Measure.sum fun i => c i • D i) univ := by
    rw [Measure.sum_apply _ .univ, Measure.sum_apply _ .univ]
    refine tsum_congr fun i => ?_
    rw [Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ]
  rw [S09.normalizedFinite, S09.normalizedFinite, h1, ← h0]
  ext A hA
  rw [Measure.smul_apply, Measure.bind_apply hA (Measurable.of_discrete).aemeasurable, Measure.bind_apply hA (Measurable.of_discrete).aemeasurable,
    lintegral_smul_measure]

theorem mixed_eq (P : ℝ) : (mixedCode P).prod (Measure.pi fun _ : Bool => I01.seedsLaw) = (S09.normalizedFinite (indexLaw P)).bind cellLaw := by
  have hD : ∀ p : ℕ × ℕ, IsProbabilityMeasure ((ringFillings p.1 p.2).map
      (@Sigma.mk (ℕ × ℕ) (fun p => RingWord p.1 p.2 × (Disk p.1 × Disk p.2)) p)) := fun p =>
    (Measure.isProbabilityMeasure_map_iff (measurable_cellMk p).aemeasurable).2 inferInstance
  have e : mixedCode P = (S09.normalizedFinite (indexLaw P)).bind fun p : ℕ × ℕ => (ringFillings p.1 p.2).map (Sigma.mk p) := by
    rw [indexLaw, ← normalized_smul_sum _ _ hD, mixedCode]
    congr 2; funext p
    split_ifs
    · rfl
    · rw [zero_smul]
  have hs : SFinite ((S09.normalizedFinite (indexLaw P)).bind fun p : ℕ × ℕ => (ringFillings p.1 p.2).map
      (@Sigma.mk (ℕ × ℕ) (fun p => RingWord p.1 p.2 × (Disk p.1 × Disk p.2)) p)) := by
    rw [← e]; unfold mixedCode S09.normalizedFinite; infer_instance
  rw [e]
  ext A hA
  rw [Measure.prod_apply hA, Measure.lintegral_bind (Measurable.of_discrete).aemeasurable (measurable_measure_prodMk_left hA).aemeasurable,
    Measure.bind_apply hA (Measurable.of_discrete).aemeasurable]
  refine lintegral_congr fun p => ?_
  have := hD p
  rw [cellLaw, Measure.prod_apply hA]

theorem ring_law : S03.U3_ring := P84.U3_ring_of P70.U3_tutte_of P73.U3_gasketWeights_of P73.E3_3_of

theorem index_prob {P : ℝ} (hP : 0 < P) : IsProbabilityMeasure (S09.normalizedFinite (indexLaw P)) := by
  have h1 : IsProbabilityMeasure (mixedCode P) := P659.mixedCode_probability ring_law hP
  have h2 : ((mixedCode P).prod (Measure.pi fun _ : Bool => I01.seedsLaw)) univ = 1 := measure_univ
  rw [mixed_eq, Measure.bind_apply .univ (Measurable.of_discrete).aemeasurable] at h2
  simp only [measure_univ, lintegral_const, one_mul] at h2
  exact ⟨h2⟩

end CriticalFK.P660
#print axioms CriticalFK.P660.index_prob
