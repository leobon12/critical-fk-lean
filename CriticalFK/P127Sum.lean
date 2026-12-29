import CriticalFK.P127Cell
import CriticalFK.P127Positive

/-! P127: the expected total width of the cheap cells is finite, so the path infimum of a free field on the
disk is positive. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT QLE.Skel LQGMetric
open scoped ENNReal Classical
namespace CriticalFK.P127
open CriticalFK.S06 MoT.Anc MoT.S03F1 MoT.S03S2

/-- The cells of one depth: at most `3/m` of them. -/
theorem count_le {m : ℝ} (h0 : 0 < m) (h1 : m ≤ 1) :
    ∑' j : ℤ, (if |(j : ℝ) * m| ≤ 1 then ENNReal.ofReal m else 0) ≤ 3 := by
  set N : ℕ := ⌊1 / m⌋₊ with hN
  have hNm : (N : ℝ) ≤ 1 / m := Nat.floor_le (by positivity)
  have hz : ∀ j ∉ Finset.Icc (-(N : ℤ)) N, (if |(j : ℝ) * m| ≤ 1 then ENNReal.ofReal m else 0) = 0 := fun j hj => by
    refine ite_eq_right fun h => hj ?_
    rw [abs_mul, abs_of_pos h0, ← le_div_iff₀ h0] at h
    have h2 : j.natAbs ≤ N := Nat.le_floor (by rw [Nat.cast_natAbs, Int.cast_abs]; exact h)
    rw [Finset.mem_Icc]; omega
  rw [tsum_eq_sum hz]
  refine (Finset.sum_le_sum fun j _ => (show _ ≤ ENNReal.ofReal m by split_ifs <;> simp)).trans ?_
  rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, show ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 by omega]
  rw [show ((2 * N + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 * N + 1 : ℕ) : ℝ) by rw [ENNReal.ofReal_natCast],
    ← ENNReal.ofReal_mul (by positivity), show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  rw [le_div_iff₀ h0] at hNm
  nlinarith

variable {κ : ℝ}

theorem width_sum (h0 : 0 < κ) (h1 : κ ≤ 1 / 4) {C κ' : ℝ} (hC : 0 < C) (hκ' : 0 < κ') :
    ∑' c : ℕ × ℤ, (if |xc κ c| ≤ 1 - κ then ENNReal.ofReal (msh κ c.1) * ENNReal.ofReal (C * rad κ c.1 ^ κ') else 0) ≠ ⊤ := by
  have hrat := rat_mem h0 h1
  have key : ∀ n : ℕ, ∑' j : ℤ, (if |xc κ (n, j)| ≤ 1 - κ then ENNReal.ofReal (msh κ n) * ENNReal.ofReal (C * rad κ n ^ κ') else 0) ≤
      ENNReal.ofReal (3 * C) * ENNReal.ofReal (rat κ ^ κ') ^ n := fun n => by
    have hm := msh_pos h0 h1 n
    have hm1 : msh κ n ≤ 1 := by linarith [msh_le_rad h0 h1 n, rad_le h0 h1 n]
    have e : ∀ j : ℤ, (if |xc κ (n, j)| ≤ 1 - κ then ENNReal.ofReal (msh κ n) * ENNReal.ofReal (C * rad κ n ^ κ') else 0) ≤
        (if |(j : ℝ) * msh κ n| ≤ 1 then ENNReal.ofReal (msh κ n) else 0) * ENNReal.ofReal (C * rad κ n ^ κ') := fun j => by
      split_ifs with a b
      · exact le_rfl
      · exact absurd (le_trans (show |(j : ℝ) * msh κ n| ≤ 1 - κ from a) (by linarith)) b
      · exact zero_le
      · exact zero_le
    refine (ENNReal.tsum_le_tsum e).trans ?_
    rw [ENNReal.tsum_mul_right]
    refine (mul_le_mul_left (count_le hm hm1) _).trans ?_
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_pow (Real.rpow_nonneg hrat.1.le _),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : rad κ n ≤ rat κ ^ n := by
      have := pow_pos hrat.1 n
      have hk : κ * κ ≤ 1 := by nlinarith
      have h4 := mul_le_mul_of_nonneg_right hk this.le
      unfold rad dep
      linarith
    have h3 : rad κ n ^ κ' ≤ (rat κ ^ κ') ^ n := by
      refine (Real.rpow_le_rpow (rad_pos h0 h1 n).le h2 hκ'.le).trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hrat.1.le, ← Real.rpow_mul hrat.1.le, mul_comm]
    nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 3 * C)]
  rw [ENNReal.tsum_prod (f := fun n j => if |xc κ (n, j)| ≤ 1 - κ then ENNReal.ofReal (msh κ n) * ENNReal.ofReal (C * rad κ n ^ κ') else 0)]
  refine ((ENNReal.tsum_le_tsum key).trans_lt ?_).ne
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.2 (tsub_pos_of_lt ?_))
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (Real.rpow_lt_one hrat.1.le hrat.2 hκ')

/-- Borel-Cantelli for the widths. -/
theorem width_ae {S : Type} [MeasurableSpace S] {μ : Measure S} (h0 : 0 < κ) (h1 : κ ≤ 1 / 4)
    {D : S → ℂ → ℂ → ℝ≥0∞} {χ : ℂ} {C κ' : ℝ} (hC : 0 < C) (hκ' : 0 < κ')
    (hb : ∀ c : ℕ × ℤ, |xc κ c| ≤ 1 - κ → μ {p | cross (D p) (χ * ctr κ c) (rad κ c.1) < ENNReal.ofReal (rad κ c.1)} ≤
      ENNReal.ofReal (C * rad κ c.1 ^ κ')) : ∀ᵐ p ∂μ, ∑' c, badw (D p) χ κ c ≠ ⊤ := by
  let A : ℕ × ℤ → Set S := fun c => toMeasurable μ {p | cross (D p) (χ * ctr κ c) (rad κ c.1) < ENNReal.ofReal (rad κ c.1)}
  let g : ℕ × ℤ → S → ℝ≥0∞ := fun c => if |xc κ c| ≤ 1 - κ then (A c).indicator fun _ => ENNReal.ofReal (msh κ c.1) else fun _ => 0
  have mg : ∀ c, Measurable (g c) := fun c => by
    simp only [g]; split_ifs
    · exact measurable_const.indicator (measurableSet_toMeasurable _ _)
    · exact measurable_const
  have hint : ∫⁻ p, ∑' c, g c p ∂μ ≠ ⊤ := by
    rw [lintegral_tsum fun c => (mg c).aemeasurable]
    refine ne_top_of_le_ne_top (width_sum h0 h1 hC hκ') (ENNReal.tsum_le_tsum fun c => ?_)
    by_cases hc : |xc κ c| ≤ 1 - κ
    · simp only [g, ite_eq_left hc]
      rw [lintegral_indicator (measurableSet_toMeasurable _ _), setLIntegral_const, measure_toMeasurable]
      exact mul_le_mul_right (hb c hc) _
    · simp only [g, ite_eq_right hc, lintegral_zero, le_refl]
  filter_upwards [ae_lt_top (Measurable.tsum mg) hint] with p hp
  refine ne_top_of_le_ne_top hp.ne (ENNReal.tsum_le_tsum fun c => ?_)
  unfold badw
  split_ifs with hc
  · have hm : p ∈ A c := subset_toMeasurable μ _ hc.2
    simp only [g, ite_eq_left hc.1]
    rw [indicator_of_mem hm]
  · exact zero_le

/-- The path infimum of the field `Fs` is positive. -/
theorem pos_Fs (hD : D4_6_proxy_repaired) (hW : U4_6_versions_repaired) (hC : U4_6_costs) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC) (hh : IsNormalizedWPGFF h P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ p ∂P.prod gam, 0 < low dWin ε (Fs h p) := by
  obtain ⟨C, κ', hC0, hκ', hb⟩ := cell_bound hD hW hC
  have mh : Measurable h := hh.1.measurable
  have fh : IsFree ⊤ kerC P h := (free_plane_iff mh).2 hh.1
  have q2 := ae_of_ae_map (measurable_Fs mh).aemeasurable ((local_spec hD).2.1 dWin _ (loc_Fs mh fh) conn_disk)
  have q : ∀ k : ℕ, ∀ χ : ℂ, χ ∈ frames → ∀ᵐ p ∂P.prod gam, ∑' c, badw (localProxy dWin (Fs h p)) χ (1 / ((k : ℝ) + 4)) c ≠ ⊤ := fun k χ hχ => by
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have h0 : 0 < 1 / ((k : ℝ) + 4) := by positivity
    have h1 : 1 / ((k : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have nχ := norm_frames χ hχ
    refine width_ae h0 h1 hC0 hκ' fun c hc => hb P h hh _ _ (rad_pos h0 h1 _) (by linarith [rad_le h0 h1 c.1]) fun z hz => ?_
    have h2 := Metric.mem_closedBall.1 hz
    rw [dist_turn nχ] at h2
    have h3 := norm_near h0 h1 hc h2
    rwa [norm_mul, RCLike.norm_conj, nχ, one_mul] at h3
  have q3 : ∀ᵐ p ∂P.prod gam, ∀ k : ℕ, ∀ χ ∈ frames.toFinset, ∑' c, badw (localProxy dWin (Fs h p)) χ (1 / ((k : ℝ) + 4)) c ≠ ⊤ :=
    ae_all_iff.2 fun k => (ae_ball_iff (Finset.countable_toSet _)).2 fun χ hχ => q k χ (List.mem_toFinset.1 hχ)
  filter_upwards [q2, q3] with p a b
  unfold low
  rw [QLE.Gb.points_dWin] at a ⊢
  exact lowerCost_pos a (fun k χ hχ => b k χ (List.mem_toFinset.2 hχ)) hε

/-- The half-plane field, pinned on the unit semicircle, read in the disk. -/
theorem pos_half (hD : D4_6_proxy_repaired) (hW : U4_6_versions_repaired) (hC : U4_6_costs) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ k ∂gaussField hWin (pinKer kerH semi), 0 < low dWin ε (S03F1.comp dWin CriticalFK.S04.uncayley k) := by
  obtain ⟨Ω, _, P, hP, h, hh⟩ := LQGMetric.GFFExist.exists_normalizedWPGFF
  have mh : Measurable h := hh.1.measurable
  have fh : IsFree ⊤ kerC P h := (free_plane_iff mh).2 hh.1
  have h2 := (free_pinned .half semi_pin.1).2
  have h3 := loc_pinned .half semi_pin.1
  exact pos_free hD hW conn_disk hε (measurable_Fs mh) (measurable_comp conf_unc) (free_Fs mh fh) (free_unc h2) (loc_Fs mh fh)
    (loc_comp conf_unc measurable_id (by show LocGFF hWin (Measure.map id _); rw [Measure.map_id]; exact h3)) (pos_Fs hD hW hC P h hh hε)

end CriticalFK.P127
