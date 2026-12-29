import CriticalFK.P418Cell
import CriticalFK.S19StatementsGeometry
import CriticalFK.S22StatementsGraphs

/-! P418: U11.7c, p.212, from the logarithmic maximal degree (U10.7-degree) alone. Given the map, two
independent area points lie on flags of one vertex with probability at most (largest degree)/(2n).
Neither P11.14 nor E11.22 is needed. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal Classical
namespace CriticalFK.P418
open ST1

variable {n : ℕ+}

theorem sampleMeasure_apply (n : ℕ+) {T : Set (ST1.Sample n)} (hT : MeasurableSet T) :
    ST1.sampleMeasure n T = ∑ c : F n, ((FiniteModel.classWeight c : ℝ≥0∞) /
      FiniteModel.partitionFunction n) * markMeasure (representative c).1.val 
        {x | (⟨c, x⟩ : ST1.Sample n) ∈ T} := by
  unfold ST1.sampleMeasure
  rw [Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Measure.smul_apply, Measure.map_apply (P266.measurable_sigmaMk c) hT, smul_eq_mul]
  rfl

theorem coincide_bound (n : ℕ+) (D : ℝ) : S22.sampledDistanceLaw n {0} ≤
    FiniteModel.finiteModelMeasure n {x | ¬ S19.DegreeBound x D} +
      2 * ENNReal.ofReal D * (4 * (n : ℝ≥0∞))⁻¹ := by
  set B : Set (F n) := {x | ¬ S19.DegreeBound x D}
  set T : Set (ST1.Sample n) := S22.sampledDistance ⁻¹' {0}
  have hT : MeasurableSet T := sampledDistance_measurable n (measurableSet_singleton 0)
  have hB : MeasurableSet (Sigma.fst ⁻¹' B : Set (ST1.Sample n)) :=
    P266.measurable_class (MeasurableSpace.measurableSet_top)
  have h1 : ST1.sampleMeasure n (Sigma.fst ⁻¹' B) = FiniteModel.finiteModelMeasure n B := by
    rw [← P266.sampleMeasure_fst, Measure.map_apply P266.measurable_class MeasurableSpace.measurableSet_top]
    rfl
  unfold S22.sampledDistanceLaw
  rw [Measure.map_apply (sampledDistance_measurable n) (measurableSet_singleton 0), ← h1]
  refine (measure_mono (show T ⊆ Sigma.fst ⁻¹' B ∪ (T \ Sigma.fst ⁻¹' B) by
    rw [union_sdiff_self]; exact subset_union_right)).trans ((measure_union_le _ _).trans ?_)
  gcongr
  rw [sampleMeasure_apply n (hT.diff hB)]
  calc _ ≤ ∑ c : F n, ((FiniteModel.classWeight c : ℝ≥0∞) / FiniteModel.partitionFunction n) *
        (2 * ENNReal.ofReal D * (4 * (n : ℝ≥0∞))⁻¹) := ?_
    _ = _ := by rw [← Finset.sum_mul, P266.weights_sum, one_mul]
  refine Finset.sum_le_sum fun c _ => mul_le_mul_right ?_ _
  by_cases hc : S19.DegreeBound c D
  · refine (measure_mono fun x hx => ?_).trans (coincide_mark _ fun a => (hc a).1)
    have h0 : ((graphDistance (representative c).1.val (S22.sampledVertex ⟨c, x⟩ 0)
      (S22.sampledVertex ⟨c, x⟩ 1) : ℕ) : ℝ) = 0 := hx.1
    exact (P266.primal_connected (representative c).1).dist_eq_zero_iff.mp (by exact_mod_cast h0)
  · rw [show {x | (⟨c, x⟩ : ST1.Sample n) ∈ T \ Sigma.fst ⁻¹' B} = ∅ from
      eq_empty_of_forall_notMem fun x hx => hx.2 hc, measure_empty]
    exact zero_le

theorem U11_7c_of (h : CriticalFK.S19.U10_7_degree) : CriticalFK.S22.U11_7c := by
  obtain ⟨A, _, hA⟩ := h.2
  have hlog : Tendsto (fun n : ℕ => A * Real.log (n + 1 : ℝ) / (2 * (n + 1 : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h2 := (h1.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)).const_mul
      (A / 2)
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply]
    field_simp
  have hε : Tendsto (fun n : ℕ => 2 * ENNReal.ofReal (A * Real.log (n + 1 : ℝ)) *
      (4 * ((S19.size n : ℕ+) : ℝ≥0∞))⁻¹) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine (ENNReal.tendsto_ofReal hlog).congr fun n => ?_
    have hn : (0 : ℝ) < 4 * (n + 1 : ℝ) := by positivity
    have e1 : (4 * ((S19.size n : ℕ+) : ℝ≥0∞)) = ENNReal.ofReal (4 * (n + 1 : ℝ)) := by
      rw [ENNReal.ofReal_mul (by norm_num), show ((S19.size n : ℕ+) : ℝ≥0∞) = ((n + 1 : ℕ) : ℝ≥0∞) from rfl,
        ← ENNReal.ofReal_natCast]
      norm_num
    rw [e1, ← ENNReal.ofReal_inv_of_pos hn, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul' (inv_pos.mpr hn).le]
    congr 1
    field_simp
    ring
  have hsum := hA.add hε
  rw [add_zero] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun n => coincide_bound (S19.size n) _

#print axioms U11_7c_of
end CriticalFK.P418
