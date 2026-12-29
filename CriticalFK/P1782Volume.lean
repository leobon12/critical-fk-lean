import CriticalFK.P1361Tight
import CriticalFK.P188Kernel
import CriticalFK.P1335Tree

/-! P1782: the scaled volume of a large critical disk stays away from zero and from infinity. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1782

theorem limit_small {s : ℝ} (hs : 0 < s) (a : ℝ) :
    S03.inverseExponentialLaw s (Iic a) ≤ ENNReal.ofReal (4 * Real.exp (-2) / s ^ 2 * a) := by
  rw [S03.inverseExponentialLaw, withDensity_apply _ measurableSet_Iic, ← lintegral_indicator measurableSet_Iic]
  calc _ ≤ ∫⁻ y, (Ioc 0 a).indicator (fun _ => ENNReal.ofReal (4 * Real.exp (-2) / s ^ 2)) y := by
        refine lintegral_mono fun y => ?_
        by_cases h1 : y ∈ Iic a
        · rw [indicator_of_mem h1]
          by_cases h2 : 0 < y
          · rw [indicator_of_mem (show y ∈ Ioc 0 a from ⟨h2, h1⟩)]
            exact ENNReal.ofReal_le_ofReal (P188.d_le hs le_rfl)
          · rw [S03.d, ite_eq_right h2, ENNReal.ofReal_zero]; exact zero_le
        · rw [indicator_of_notMem h1]; exact zero_le
    _ = _ := by
        rw [lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]

theorem small_tail {e : ℝ} (he : 0 < e) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ l : ℕ in atTop, S03.criticalDisk l {D | S03.v l * S03.diskVolume D < a} ≤ ENNReal.ofReal e := by
  have h := P484.volume_limit
  have hs : 0 < Real.pi / Real.sqrt 8 := by positivity
  set M := 4 * Real.exp (-2) / (Real.pi / Real.sqrt 8) ^ 2 with hM
  have hM0 : 0 < M := by positivity
  let μ : ℕ → ProbabilityMeasure ℝ := fun k =>
    ⟨S03.scaledVolumeLaw k (S03.v k), by
      have := h.1 k
      exact (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).mpr inferInstance⟩
  let ν : ProbabilityMeasure ℝ := ⟨S03.inverseExponentialLaw (Real.pi / Real.sqrt 8), h.2.1⟩
  have ht : Tendsto μ atTop (𝓝 ν) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr h.2.2.2.2.2
  refine ⟨e / (2 * M), by positivity, ?_⟩
  have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht (isClosed_Iic (a := e / (2 * M)))
  have h2 : (ν : Measure ℝ) (Iic (e / (2 * M))) < ENNReal.ofReal e := by
    refine (limit_small hs _).trans_lt ((ENNReal.ofReal_lt_ofReal_iff he).2 ?_)
    rw [← hM]; field_simp; norm_num
  filter_upwards [eventually_lt_of_limsup_lt (h1.trans_lt h2)] with l hl
  change S03.scaledVolumeLaw l (S03.v l) (Iic _) < _ at hl
  rw [S03.scaledVolumeLaw, Measure.map_apply Measurable.of_discrete measurableSet_Iic] at hl
  refine le_trans (measure_mono fun D hD => ?_) hl.le
  exact le_of_lt (show S03.v l * S03.diskVolume D < _ from hD)

theorem middle : ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ᶠ l : ℕ in atTop,
    ENNReal.ofReal (1 / 2) ≤ S03.criticalDisk l {D | a ≤ S03.v l * S03.diskVolume D ∧ S03.v l * S03.diskVolume D ≤ A} := by
  obtain ⟨a, ha, h1⟩ := small_tail (e := 1 / 4) (by norm_num)
  obtain ⟨A, hA, h2⟩ := P1361.disk_tail (η := ENNReal.ofReal (1 / 4)) (ENNReal.ofReal_pos.2 (by norm_num))
  refine ⟨a, A, ha, by linarith, h1.mono fun l h1 => ?_⟩
  have := P484.volume_limit.1 l
  set S := {D : S03.Disk l | a ≤ S03.v l * S03.diskVolume D ∧ S03.v l * S03.diskVolume D ≤ A}
  have h3 : (1 : ℝ≥0∞) ≤ S03.criticalDisk l S + ENNReal.ofReal (1 / 2) := by
    calc (1 : ℝ≥0∞) = S03.criticalDisk l univ := measure_univ.symm
      _ ≤ S03.criticalDisk l (S ∪ ({D | S03.v l * S03.diskVolume D < a} ∪ {D | A < S03.v l * S03.diskVolume D})) := by
          refine measure_mono fun D _ => ?_
          by_cases p : a ≤ S03.v l * S03.diskVolume D
          · by_cases q : S03.v l * S03.diskVolume D ≤ A
            · exact .inl ⟨p, q⟩
            · exact .inr (.inr (not_le.1 q))
          · exact .inr (.inl (not_le.1 p))
      _ ≤ _ := (measure_union_le _ _).trans (add_le_add le_rfl ((measure_union_le _ _).trans (add_le_add h1 (h2 l))))
      _ = _ := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have h4 : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  rw [h4] at h3
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h3

theorem volume_apply (l : ℕ) (V : Set ℤ) : S03.volumeLaw l V = S03.criticalDisk l {D | (S03.diskVolume D : ℤ) ∈ V} := by
  rw [S03.volumeLaw, Measure.map_apply .of_discrete .of_discrete]; rfl

end CriticalFK.P1782
