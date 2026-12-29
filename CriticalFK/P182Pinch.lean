import CriticalFK.P182Select
import CriticalFK.P182Blocks
import CriticalFK.P182Analytic
import CriticalFK.P182Transfer

/-! L5.12: no macroscopic pinch on a fresh critical boundary, with rate `C / log p`. -/
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal Classical
namespace CriticalFK.P182
open S03 S09

theorem far_sum_upper (H : CriticalFinite) {C₁ C₂ : ℝ} (h1 : 0 < C₁) (h2 : 0 < C₂)
    (hf : ∀ p : ℕ, C₁ * log (p + 2) / (p + 1 : ℝ) ^ 2 ≤ f p ∧ f p ≤ C₂ * log (p + 2) / (p + 1 : ℝ) ^ 2)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (p : ℕ) :
    ∑ x ∈ farPairs p δ, (criticalDisk p).real (eqEvent p x.1 x.2) ≤
      C₂ ^ 2 / (C₁ * δ ^ 4) * log (p + 2) := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hL : 0 < log (p + 2 : ℝ) := log_pos (by linarith)
  have hone : ∀ x ∈ farPairs p δ, (criticalDisk p).real (eqEvent p x.1 x.2) ≤
      C₂ ^ 2 / (C₁ * δ ^ 4) * log (p + 2) / (p + 1) ^ 2 := by
    intro x hx
    obtain ⟨hx1, hlt, h3, h4⟩ := Finset.mem_filter.mp hx
    have hj := Finset.mem_range.mp (Finset.mem_product.mp hx1).2
    rw [equal_real H hlt hj]
    apply ratio_upper h1 h2 hf hδ hδ1 (by omega)
    · rw [Nat.cast_sub hlt.le]; exact h3
    · rw [Nat.cast_sub hlt.le]; exact h4
  have hcard : ((farPairs p δ).card : ℝ) ≤ (p + 1) ^ 2 := by
    have h : (farPairs p δ).card ≤ p * p :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_product, Finset.card_range])
    have h' : ((farPairs p δ).card : ℝ) ≤ p * p := by exact_mod_cast h
    nlinarith
  calc _ ≤ (farPairs p δ).card • (C₂ ^ 2 / (C₁ * δ ^ 4) * log (p + 2) / (p + 1) ^ 2) :=
        Finset.sum_le_card_nsmul _ _ _ hone
    _ ≤ (p + 1 : ℝ) ^ 2 * (C₂ ^ 2 / (C₁ * δ ^ 4) * log (p + 2) / (p + 1) ^ 2) := by
        rw [nsmul_eq_mul]; gcongr
    _ = _ := by field_simp

/-- The quantitative estimate. -/
theorem pinch_rate (hc : S03.U3_criticalDisk) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ C > 0, ∃ p₀ : ℕ, 2 ≤ p₀ ∧ ∀ p ≥ p₀, (criticalDisk p (pinchEvent p ε)).toReal ≤ C / log p := by
  have H : CriticalFinite := fun p => ⟨(hc.1 p).1.ne', (hc.1 p).2.1⟩
  obtain ⟨C₁, C₂, h1, h2, hf⟩ := hc.2.2.1
  obtain ⟨N, hN⟩ := exists_nat_gt (16 / ε)
  have hNr : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hN0 : 0 < N := by exact_mod_cast hNr
  have hNε : 1 / (N : ℝ) ≤ ε / 16 := by
    rw [div_le_div_iff₀ hNr (by norm_num)]
    have := (div_lt_iff₀ hε).mp hN
    linarith
  let K : ℝ := C₂ ^ 2 / (C₁ * (ε / 4) ^ 4)
  let c : ℝ := C₁ ^ 2 / (12 * C₂)
  have hK : 0 < K := by positivity
  have hc0 : 0 < c := by positivity
  refine ⟨(N : ℝ) ^ 2 * (16 * K / c), by positivity, ?_⟩
  have hlog : Tendsto (fun p : ℕ => log (p : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ p : ℕ in atTop, 2 ≤ p ∧ 8 / ε ≤ (p : ℝ) ∧ -2 * log (ε / 8) ≤ log p ∧
      3 * log 3 ≤ log (p : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 / ε),
      hlog.eventually_ge_atTop (-2 * log (ε / 8)), hlog.eventually_ge_atTop (3 * log 3)]
      with p a b c d using ⟨a, b, c, d⟩
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.mp hev
  refine ⟨max p₀ 2, le_max_right _ _, fun p hp => ?_⟩
  obtain ⟨hp2, hp8, hl1, hl3⟩ := hp₀ p ((le_max_left _ _).trans hp)
  have := criticalDisk_prob H p
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hl3' : 0 < log (3 : ℝ) := log_pos (by norm_num)
  have hlp : 0 < log (p : ℝ) := log_pos (by linarith)
  have hεp : 8 ≤ ε * p := by rwa [div_le_iff₀ hε, mul_comm] at hp8
  -- length of the shift
  let m : ℕ := ⌊ε * p / 8⌋₊
  have hm1 : 1 ≤ m := Nat.le_floor (by push_cast; linarith)
  have hmle : (m : ℝ) ≤ ε * p / 8 := Nat.floor_le (by positivity)
  have hmge : ε * p / 8 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  let L : ℝ := c * (log (m + 2) ^ 2 - log 3 ^ 2)
  have hLlow : c / 8 * log p ^ 2 ≤ L := by
    have h5 : log (p : ℝ) / 2 ≤ log (m + 2) := by
      have : log (p : ℝ) + log (ε / 8) ≤ log (m + 2) := by
        rw [← log_mul hp0.ne' (by positivity)]
        exact log_le_log (by positivity) (by linarith)
      linarith
    have h6 : log (p : ℝ) ^ 2 / 4 ≤ log (m + 2 : ℝ) ^ 2 := by nlinarith
    have h7 : 9 * log (3 : ℝ) ^ 2 ≤ log (p : ℝ) ^ 2 := by nlinarith
    calc c / 8 * log p ^ 2 = c * (log p ^ 2 / 8) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hc0.le
        nlinarith [sq_nonneg (log (3 : ℝ))]
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hLlow
  have hlog2 : log (p + 2 : ℝ) ≤ 2 * log p := by
    rw [← Nat.cast_ofNat (R := ℝ), ← log_pow]
    apply log_le_log (by positivity)
    push_cast; nlinarith
  -- arcs which contain a separated pair
  let good : Finset (ℕ × ℕ) := ((Finset.range N) ×ˢ (Finset.range N)).filter fun y =>
    ∃ i ∈ block p N y.1, ∃ j ∈ block p N y.2, i < j ∧ ε * p ≤ (j : ℝ) - i ∧
      ε * p ≤ (p : ℝ) - ((j : ℝ) - i)
  have hcover : pinchEvent p ε ⊆ ⋃ y ∈ good,
      {D | ∃ i ∈ block p N y.1, ∃ j ∈ block p N y.2, boundaryEqual D i j} := by
    intro D hD
    obtain ⟨i, j, hij, hj, he, h3, h4⟩ := pinch_pair (by omega) hε hD
    obtain ⟨bi, bi'⟩ := mem_block (hij.trans hj) hN0
    obtain ⟨bj, bj'⟩ := mem_block hj hN0
    exact mem_iUnion₂.mpr ⟨(i * N / p, j * N / p), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr bi', Finset.mem_range.mpr bj'⟩,
        i, bi, j, bj, hij, h3, h4⟩, i, bi, j, bj, he⟩
  have hdiam : (p : ℝ) / N ≤ ε * p / 16 := by
    calc (p : ℝ) / N = p * (1 / N) := by ring
      _ ≤ p * (ε / 16) := by gcongr
      _ = _ := by ring
  have hone : ∀ y ∈ good, (criticalDisk p).real
      {D | ∃ i ∈ block p N y.1, ∃ j ∈ block p N y.2, boundaryEqual D i j} ≤ 16 * K / c / log p := by
    intro y hy
    obtain ⟨-, i₀, hi₀, j₀, hj₀, hij₀, h3, h4⟩ := Finset.mem_filter.mp hy
    have hab : y.1 < y.2 := by
      rcases lt_trichotomy y.1 y.2 with h | h | h
      · exact h
      · exfalso
        rw [← h] at hj₀
        have := block_close hN0 hj₀ hi₀
        nlinarith
      · exact absurd (block_lt h hj₀ hi₀).1 (by omega)
    have hIJ : ∀ i ∈ block p N y.1, ∀ j ∈ block p N y.2, i < j ∧ j < p :=
      fun i hi j hj => block_lt hab hi hj
    have hd1 : ∀ i ∈ block p N y.1, ∀ j ∈ block p N y.2, ε * p * (7 / 8) ≤ (j : ℝ) - i := by
      intro i hi j hj
      have a1 := block_close hN0 hi hi₀
      have a2 := block_close hN0 hj₀ hj
      linarith
    have hd2 : ∀ i ∈ block p N y.1, ∀ j ∈ block p N y.2,
        ε * p * (7 / 8) ≤ (p : ℝ) - ((j : ℝ) - i) := by
      intro i hi j hj
      have a1 := block_close hN0 hi₀ hi
      have a2 := block_close hN0 hj hj₀
      linarith
    have hb := arcs_bound H (m := m) (δ := ε / 4) (L := L) hIJ
      (fun i hi j hj => by have := hd1 i hi j hj; nlinarith)
      (fun i hi j hj => by have := hd2 i hi j hj; nlinarith)
      (fun i hi j hj => by
        have a := hd1 i hi j hj
        have b := (hIJ i hi j hj).1
        have : ((2 * m : ℕ) : ℝ) ≤ ((j - i : ℕ) : ℝ) := by
          rw [Nat.cast_sub b.le]; push_cast; linarith
        exact_mod_cast this)
      hm1 hL0.le (fun d hd => inner_sum_lower h1 h2 hf hm1 hd)
    have hu := far_sum_upper H h1 h2 hf (δ := ε / 4) (by positivity) (by linarith) p
    have hb' := (hb.trans hu).trans (mul_le_mul_of_nonneg_left hlog2 hK.le)
    rw [← le_div_iff₀ hL0] at hb'
    calc _ ≤ K * (2 * log p) / L := hb'
      _ ≤ K * (2 * log p) / (c / 8 * log p ^ 2) := by gcongr
      _ = _ := by field_simp; ring
  have hcard : (good.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h : good.card ≤ N * N :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_product, Finset.card_range])
    have h' : (good.card : ℝ) ≤ N * N := by exact_mod_cast h
    rwa [sq]
  calc (criticalDisk p).real (pinchEvent p ε)
      ≤ ∑ y ∈ good, (criticalDisk p).real
          {D | ∃ i ∈ block p N y.1, ∃ j ∈ block p N y.2, boundaryEqual D i j} :=
        (measureReal_mono hcover (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ good.card • (16 * K / c / log p) := Finset.sum_le_card_nsmul _ _ _ hone
    _ ≤ (N : ℝ) ^ 2 * (16 * K / c / log p) := by rw [nsmul_eq_mul]; gcongr
    _ = _ := by ring

theorem L5_12_fresh_of (hc : S03.U3_criticalDisk) : S09.L5_12_fresh := by
  have H : CriticalFinite := fun p => ⟨(hc.1 p).1.ne', (hc.1 p).2.1⟩
  refine ⟨fun ε hε => ?_, pinch_rate hc⟩
  obtain ⟨C, -, p₀, -, hb⟩ := pinch_rate hc (min ε (1 / 4)) (lt_min hε (by norm_num))
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  have hprob := criticalDisk_prob H
  rw [← ENNReal.tendsto_toReal_iff (fun p => measure_ne_top _ _) ENNReal.zero_ne_top,
    ENNReal.toReal_zero]
  have hlog : Tendsto (fun p : ℕ => C / log (p : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hlog
  filter_upwards [eventually_ge_atTop p₀] with p hp
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun D hD => ?_)) (hb p hp)
  have hD' : ε * p ≤ (maximalPinch D : ℝ) := hD
  exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg p)) hD'
end CriticalFK.P182
