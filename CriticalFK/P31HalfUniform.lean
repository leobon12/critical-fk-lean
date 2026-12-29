import CriticalFK.P31HalfBands

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

theorem half_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {κ r : ℝ}
    (hN : MoT.Lev.IsPoisson N (MoT.Lev.leb.prod (halfMeasure κ r)) P)
    (hm : Measurable N) (hκ : 0 ≤ κ) (hr0 : 0 < r) (hr2 : r < 2) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      TendstoUniformlyOn (fun n => halfTruncation (halfMeasure κ r) (N ω) n)
        (halfLimit (halfMeasure κ r) (N ω)) atTop (Iic T) := by
  let q : ℝ := (1 / 2) ^ ((2 - r) / 4)
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have han : ∀ n, bandThreshold r n = q ^ n := by
    intro n
    unfold bandThreshold cutoff
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hsq : ∀ n, cutoff n ^ ((2 - r) / 2) = (q ^ 2) ^ n := by
    intro n
    rw [← pow_mul, mul_comm, pow_mul, ← han n]
    unfold bandThreshold
    rw [← Real.rpow_natCast (cutoff n ^ _), ← Real.rpow_mul (cutoff_pos n).le]
    congr 1
    push_cast
    ring
  have hBC : ∀ᵐ ω ∂P, ∀ T : ℕ, ∀ᶠ n in atTop,
      ¬(HalfGood (N ω) ∧ ∃ t ≤ ((T + 1 : ℕ) : ℝ≥0),
        2 * bandThreshold r n ≤
          |halfTruncation (halfMeasure κ r) (N ω) (n + 1) t -
            halfTruncation (halfMeasure κ r) (N ω) n t|) := by
    rw [ae_all_iff]
    intro T
    refine ae_eventually_notMem (ne_top_of_le_ne_top ?_
      (ENNReal.tsum_le_tsum fun n =>
        half_band_bound hN hm hκ hr0 hr2 ((T + 1 : ℕ) : ℝ≥0) (by positivity) n))
    have hs : Summable fun n =>
        2 * (((T + 1 : ℕ) : ℝ≥0) : ℝ) * (κ / (2 - r)) * cutoff n ^ ((2 - r) / 2) := by
      simp only [hsq]
      exact (summable_geometric_of_lt_one (sq_nonneg q)
        (pow_lt_one₀ hq0.le hq1 two_ne_zero)).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => ?_) hs]
    · exact ENNReal.ofReal_ne_top
    · exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (NNReal.coe_nonneg _))
        (div_nonneg hκ (sub_pos.mpr hr2).le)) (Real.rpow_nonneg (cutoff_pos n).le _)
  filter_upwards [hBC, half_good_ae hN hm hκ hr0] with ω hω hg T
  obtain ⟨T', hT'⟩ := exists_nat_ge T
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hω T')
  have hstep : ∀ n, n₀ ≤ n → ∀ t ≤ T,
      |halfTruncation (halfMeasure κ r) (N ω) (n + 1) t -
        halfTruncation (halfMeasure κ r) (N ω) n t| ≤ 2 * q ^ n := by
    intro n hn t ht
    by_contra hc
    rw [not_le, ← han] at hc
    exact hn₀ n hn ⟨hg, t, ht.trans (hT'.trans (Nat.cast_le.mpr T'.le_succ)), hc.le⟩
  have hgeo : ∀ t ≤ T, ∀ n, n₀ ≤ n →
      dist (halfTruncation (halfMeasure κ r) (N ω) n t)
        (halfLimit (halfMeasure κ r) (N ω) t) ≤ 2 * q ^ n / (1 - q) := by
    intro t ht n hn
    have hu : ∀ k, dist (halfTruncation (halfMeasure κ r) (N ω) (n + k) t)
        (halfTruncation (halfMeasure κ r) (N ω) (n + (k + 1)) t) ≤
          (2 * q ^ n) * q ^ k := by
      intro k
      rw [dist_comm, Real.dist_eq, ← add_assoc]
      refine (hstep (n + k) (hn.trans (Nat.le_add_right _ _)) t ht).trans (le_of_eq ?_)
      rw [pow_add, mul_assoc]
    have hc := cauchySeq_of_le_geometric q _ hq1 hu
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
    have hl' : Tendsto (fun m => halfTruncation (halfMeasure κ r) (N ω) m t)
        atTop (𝓝 l) := by
      refine (tendsto_add_atTop_iff_nat n).mp (hl.congr fun k => ?_)
      rw [add_comm]
    rw [show halfLimit (halfMeasure κ r) (N ω) t = l from hl'.limUnder_eq]
    exact dist_le_of_le_geometric_of_tendsto₀ q _ hq1 hu hl
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have he : Tendsto (fun n => 2 * q ^ n / (1 - q)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul 2).div_const (1 - q)
  filter_upwards [he.eventually_lt_const hε, eventually_ge_atTop n₀] with n h1 h2 t ht
  rw [dist_comm]
  exact (hgeo t ht n h2).trans_lt h1

theorem half_cadlag {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {κ r : ℝ}
    (hN : MoT.Lev.IsPoisson N (MoT.Lev.leb.prod (halfMeasure κ r)) P)
    (hm : Measurable N) (hκ : 0 ≤ κ) (hr0 : 0 < r) (hr2 : r < 2) :
    ∀ᵐ ω ∂P, IsCadlag (halfLimit (halfMeasure κ r) (N ω)) := by
  filter_upwards [half_uniform hN hm hκ hr0 hr2, half_good_ae hN hm hκ hr0]
    with ω hu hg
  exact MoT.Pf.S27_F1.cadlag_of_uniform (cadlag_halfTruncation _ hg.1) hu

end CriticalFK.P31
