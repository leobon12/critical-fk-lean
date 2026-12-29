import CriticalFK.S01StatementsCylinder
import CriticalFK.P08Markov
import MoT.S03A10AG
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal

namespace CriticalFK.P08

/-- Convergence in probability controls one quantile on an eventual interval. -/
theorem half_bound_of_convergence
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ → Ω → ℝ} {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (hXY : TendstoInMeasure P X (𝓝[<] (2 : ℝ)) Y) :
    ∃ γ₀ T : ℝ, γ₀ ∈ Ioo 0 2 ∧ 1 ≤ T ∧
      ∀ γ ∈ Ioo γ₀ 2, P {ω | T < X γ ω} ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
  have he : (⋂ n : ℕ, {ω | (n : ℝ) < Y ω}) = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro ω hω
    obtain ⟨n, hn⟩ := exists_nat_ge (Y ω)
    exact (not_lt_of_ge hn) (mem_iInter.1 hω n)
  have ht := tendsto_measure_iInter_atTop
    (fun n : ℕ => nullMeasurableSet_lt aemeasurable_const hY)
    (show Antitone (fun n : ℕ => {ω | (n : ℝ) < Y ω}) from
      fun n m hnm ω hω => lt_of_le_of_lt (show (n : ℝ) ≤ m by exact_mod_cast hnm) hω)
    ⟨0, measure_ne_top P _⟩
  rw [he, measure_empty] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds
    (show (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 4 : ℝ) by positivity))).exists
  have hc := (tendstoInMeasure_iff_norm.1 hXY 1 zero_lt_one).eventually
    (gt_mem_nhds (show (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 4 : ℝ) by positivity))
  obtain ⟨γ₀, hγ₀, hγ⟩ :=
    (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset (by norm_num : (1 : ℝ) < 2)).1 hc
  refine ⟨γ₀, n + 1, ⟨by linarith [hγ₀.1], hγ₀.2⟩, by simp, ?_⟩
  intro γ hγ'
  have hsub : {ω | (n : ℝ) + 1 < X γ ω} ⊆
      {ω | (n : ℝ) < Y ω} ∪ {ω | 1 ≤ ‖X γ ω - Y ω‖} := by
    intro ω hω
    change (n : ℝ) + 1 < X γ ω at hω
    by_cases hy : (n : ℝ) < Y ω
    · exact Or.inl hy
    · exact Or.inr (le_trans (by linarith) (le_abs_self (X γ ω - Y ω)))
  calc
    P {ω | (n : ℝ) + 1 < X γ ω} ≤
        P ({ω | (n : ℝ) < Y ω} ∪ {ω | 1 ≤ ‖X γ ω - Y ω‖}) := measure_mono hsub
    _ ≤ P {ω | (n : ℝ) < Y ω} + P {ω | 1 ≤ ‖X γ ω - Y ω‖} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (1 / 4 : ℝ) + ENNReal.ofReal (1 / 4 : ℝ) :=
      add_le_add hn.le (hγ hγ').le
    _ = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)]
      norm_num

def diskBump : ContDiffBump (0 : ℂ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

theorem diskBump_test : S01.TestIn (S01.diskWindow 0 1)
    ⟨diskBump, diskBump.continuous⟩ := by
  refine ⟨diskBump.hasCompactSupport, ?_⟩
  change tsupport diskBump ⊆ Metric.ball 0 1
  rw [diskBump.tsupport_eq]
  exact Metric.closedBall_subset_ball (by norm_num [diskBump])

theorem normalized_disk_eq (γ : ℝ) (h : DiskField) :
    S01.normalizedChaos γ h (Metric.ball 0 (1 / 2 : ℝ)) =
      F12.normalizedDiskMass γ h := by
  simp [S01.normalizedChaos, F12.normalizedDiskMass, F12.areaDivisor,
    Measure.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem disk_mass_le_test {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ h ∂diskLaw, F12.normalizedDiskMass γ h ≤
      ENNReal.ofReal (∫ z, diskBump z ∂S01.normalizedChaos γ h) := by
  filter_upwards [S03A10A.good_zb hγ disk_gff] with h hh
  let μ := S01.normalizedChaos γ h
  have hfin : μ (tsupport diskBump) < ⊤ := by
    dsimp [μ, S01.normalizedChaos]
    exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.2
      (ENNReal.ofReal_ne_zero_iff.2 (by nlinarith [hγ.2]))).lt_top
      (hh.lim.2.1 _ diskBump.hasCompactSupport diskBump_test.2)
  have hi : Integrable diskBump μ :=
    (integrableOn_iff_integrable_of_support_subset (subset_tsupport diskBump)).1
      (diskBump.continuous.continuousOn.integrableOn_of_subset_isCompact
        diskBump.hasCompactSupport (isClosed_tsupport _).measurableSet Subset.rfl hfin.ne)
  rw [← normalized_disk_eq γ h, ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun z => diskBump.nonneg)]
  calc
    μ (Metric.ball 0 (1 / 2 : ℝ)) =
        ∫⁻ z in Metric.ball 0 (1 / 2 : ℝ), (1 : ℝ≥0∞) ∂μ := by simp
    _ ≤ ∫⁻ z in Metric.ball 0 (1 / 2 : ℝ), ENNReal.ofReal (diskBump z) ∂μ := by
      apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
      intro z hz
      rw [diskBump.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]
      simp
    _ ≤ ∫⁻ z, ENNReal.ofReal (diskBump z) ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl

/-- The display (2.1) hypothesis supplies the one quantile needed by the bootstrap. -/
theorem disk_half_bound_of_E2_1 (h1 : S01.E2_1) :
    ∃ γ₀ T : ℝ, γ₀ ∈ Ioo 0 2 ∧ 1 ≤ T ∧
      ∀ γ ∈ Ioo γ₀ 2,
        diskLaw {h | ENNReal.ofReal T < F12.normalizedDiskMass γ h} ≤
          ENNReal.ofReal (1 / 2 : ℝ) := by
  let := F12.diskLaw_probability
  obtain ⟨_, hYm, hconv⟩ := (h1.2 0 1 zero_lt_one).2.2.1
    ⟨diskBump, diskBump.continuous⟩ diskBump_test
  obtain ⟨γ₀, T, hγ₀, hT, htail⟩ := half_bound_of_convergence (P := diskLaw) hYm hconv
  refine ⟨γ₀, T, hγ₀, hT, fun γ hγ => ?_⟩
  refine le_trans (measure_mono_ae ?_) (htail γ hγ)
  filter_upwards [disk_mass_le_test ⟨hγ₀.1.trans hγ.1, hγ.2⟩] with h hh
  exact fun hx => (ENNReal.ofReal_lt_ofReal_iff'.1 (hx.trans_le hh)).1

end CriticalFK.P08
