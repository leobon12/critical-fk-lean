import CriticalFK.P31HalfMarks
import CriticalFK.P31JumpBands

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma finite_ae_marks {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hN : MoT.Lev.IsPoisson N (MoT.Lev.leb.prod μ) P) (hμ : μ univ ≠ 0) :
    ∀ᵐ ω ∂P, ∃ (J : Set ℝ≥0) (m : ℝ≥0 → ℝ), J.Countable ∧
      N ω = MoT.Lev.markMeasure J m := by
  let a := μ univ
  have ha0 : a ≠ 0 := hμ
  have hatop : a ≠ ⊤ := measure_ne_top _ _
  let ν : Measure ℝ := a⁻¹ • μ
  have hprob : IsProbabilityMeasure ν := ⟨by
    change a⁻¹ * a = 1
    exact ENNReal.inv_mul_cancel ha0 hatop⟩
  let μt : Measure ℝ≥0 := a.toNNReal • MoT.Lev.leb
  have hns : NullSingletonClass μt := ⟨fun t => by
    change (a.toNNReal • MoT.Lev.leb) {t} = 0
    rw [Measure.smul_apply, leb_singleton, smul_zero]⟩
  have hint : MoT.Lev.leb.prod μ = μt ⊗ₘ Kernel.const ℝ≥0 ν := by
    have he : μ = a.toNNReal • ν := by
      dsimp [ν]
      rw [ENNReal.smul_def, ENNReal.coe_toNNReal hatop, smul_smul,
        ENNReal.mul_inv_cancel ha0 hatop, one_smul]
    rw [Measure.compProd_const, he]
    change MoT.Lev.leb.prod (a.toNNReal • ν) = (a.toNNReal • MoT.Lev.leb).prod ν
    rw [Measure.prod_smul_right, Measure.prod_smul_left]
  rw [hint] at hN
  obtain ⟨J, m, -, -, hJ, -⟩ := MoT.Pf.S02_B1b.labels hN
  filter_upwards [hJ] with ω hω
  exact ⟨J ω, fun t => m t ω, hω⟩

lemma markMeasure_time_le_one (J : Set ℝ≥0) (m : ℝ≥0 → ℝ) (t : ℝ≥0) :
    MoT.Lev.markMeasure J m ({t} ×ˢ univ) ≤ 1 := by
  classical
  by_cases ht : t ∈ J
  · rw [MoT.POIA.markMeasure_singleton ht MeasurableSet.univ]
    simp
  · have hz : MoT.Lev.markMeasure J m ({t} ×ˢ univ) = 0 := by
      rw [MoT.Lev.markMeasure, Measure.sum_apply _ ((measurableSet_singleton t).prod .univ)]
      apply ENNReal.tsum_eq_zero.mpr
      intro s
      rw [Measure.dirac_apply' _ ((measurableSet_singleton t).prod .univ), indicator_of_notMem]
      intro h
      exact ht ((mem_singleton_iff.mp h.1) ▸ s.property)
    rw [hz]
    exact bot_le

theorem signed_tail_simple {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {c : ℝ} (hc : 0 < c) (r : Index) (skew : Bool)
    (hN : MoT.Lev.IsPoisson N (intensity c r skew) P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ t : ℝ≥0,
      N ω ({t} ×ˢ {x : ℝ | cutoff n < |x|}) ≤ 1 := by
  apply ae_all_iff.mpr
  intro n
  let B : Set ℝ := {x | cutoff n < |x|}
  have hB : MeasurableSet B := measurableSet_lt measurable_const measurable_abs
  have hmass := levy_tail_mass hc.le r skew (cutoff_pos n)
  have hfin : IsFiniteMeasure ((levyMeasure c r skew).restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hmass.trans_lt ENNReal.ofReal_lt_top⟩
  have hpos : (levyMeasure c r skew).restrict B univ ≠ 0 := by
    rw [Measure.restrict_apply_univ, hmass]
    apply (ENNReal.ofReal_pos.mpr _).ne'
    have hw := positiveWeight_pos skew r
    have hr : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one r.property.1
    have hcut := cutoff_pos n
    positivity
  have hn : MoT.Lev.IsPoisson (fun ω => (N ω).restrict (univ ×ˢ B))
      (MoT.Lev.leb.prod ((levyMeasure c r skew).restrict B)) P := by
    simpa only [intensity, ← Measure.prod_restrict, Measure.restrict_univ] using
      MoT.POIA.isPoisson_restrict hN (MeasurableSet.univ.prod hB)
  filter_upwards [finite_ae_marks hn hpos] with ω hω t
  obtain ⟨J, m, -, he⟩ := hω
  have h := markMeasure_time_le_one J m t
  rw [← he, Measure.restrict_apply ((measurableSet_singleton t).prod .univ)] at h
  simpa only [prod_inter_prod, inter_univ, univ_inter] using h

end CriticalFK.P31
