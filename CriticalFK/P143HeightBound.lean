import CriticalFK.P143Occupation
import CriticalFK.P143Sums

/-! # P143, part 10. `P(overshoot of the level n is at most 1) ≤ C / √n` -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P143
open F04 MoT.Lev

variable {μ : Measure SP} {δ : ℝ≥0}

lemma low_real (hμ : IsC μ) (hδ : 0 < δ) (i : ℕ) :
    μ (low δ i) ≤ ENNReal.ofReal ((upP μ δ).toReal⁻¹ * (1 / √((i : ℝ) + 2))) := by
  have := hμ.prob
  have hc0 : 0 < (upP μ δ).toReal := ENNReal.toReal_pos (upP_pos hμ hδ).ne' (measure_ne_top _ _)
  have h1 := stayP_bound hμ (i + 1)
  have h2 := low_bound hμ hδ i
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (low δ i))]
  apply ENNReal.ofReal_le_ofReal
  have hs : stayP μ (i + 1) ≠ ⊤ := measure_ne_top _ _
  have h1' := ENNReal.toReal_mono ENNReal.one_ne_top h1
  have h2' := ENNReal.toReal_mono hs h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_one] at h1'
  rw [ENNReal.toReal_mul] at h2'
  set s := (stayP μ (i + 1)).toReal with hsdef
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have e : (((i + 1 : ℕ) : ℝ≥0∞) + 1).toReal = (i : ℝ) + 2 := by
    rw [ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top, ENNReal.toReal_natCast,
      ENNReal.toReal_one]
    push_cast; ring
  rw [e] at h1'
  have hq : 0 < √((i : ℝ) + 2) := by positivity
  have hq2 : √((i : ℝ) + 2) ^ 2 = i + 2 := Real.sq_sqrt (by positivity)
  have h3 : s ≤ 1 / √((i : ℝ) + 2) := by
    rw [le_div_iff₀ hq]
    have : (s * √((i : ℝ) + 2)) ^ 2 ≤ 1 := by rw [mul_pow, hq2]; nlinarith
    nlinarith [mul_nonneg hs0 hq.le]
  rw [inv_mul_eq_div, le_div_iff₀ hc0]
  linarith

lemma low_window (hμ : IsC μ) (hδ : 0 < δ) {L i : ℕ} (hL : 1 ≤ L) (hi : L ≤ i) :
    μ (low δ i ∩ {w | w.val (pt δ i) ∈ Ioo ((4 * L : ℝ) - 2) (8 * L)}) ≤
      ENNReal.ofReal (24 * L / ((upP μ δ).toReal * δ) * (1 / ((i : ℝ) * √i))) := by
  have := hμ.prob
  have hc0 : 0 < (upP μ δ).toReal := ENNReal.toReal_pos (upP_pos hμ hδ).ne' (measure_ne_top _ _)
  set c0 := (upP μ δ).toReal with hc0'
  let h := i / 2
  have hh : h + (i - h) = i := by omega
  have hpos : 0 < i - h := by omega
  have hpt : 0 < pt δ (i - h) := by
    have := pt_strictMono hδ hpos
    simpa using this
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hsub : low δ i ∩ {w : SP | w.val (pt δ i) ∈ Ioo ((4 * L : ℝ) - 2) (8 * L)} ⊆
      low δ h ∩ {w | w.val (pt δ h + pt δ (i - h)) ∈ Ioo ((4 * L : ℝ) - 2) (8 * L)} := by
    rintro w ⟨h1, h2⟩
    refine ⟨fun j hj => h1 j (hj.trans (Nat.div_le_self _ _)), ?_⟩
    rw [← pt_add, hh]
    exact h2
  refine (measure_mono hsub).trans ((smooth_bound hμ (past_low hμ h) measurableSet_Ioo
    fun y => window_bound hμ hpt (by linarith) y).trans ?_)
  refine (mul_le_mul_left (low_real hμ hδ h) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hδ' : (0 : ℝ) < δ := hδ
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
  have hsi : 0 < √(i : ℝ) := Real.sqrt_pos.2 hi0
  have b1 : 1 / √((h : ℝ) + 2) ≤ 2 / √i := by
    rw [div_le_div_iff₀ (by positivity) hsi, one_mul]
    have h4 : (i : ℝ) ≤ 4 * (h + 2) := by exact_mod_cast (by omega : i ≤ 4 * (h + 2))
    calc √(i : ℝ) ≤ √(4 * ((h : ℝ) + 2)) := Real.sqrt_le_sqrt h4
      _ = 2 * √((h : ℝ) + 2) := by
        rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
  have b2 : (8 * (L : ℝ) - (4 * L - 2)) / (pt δ (i - h) : ℝ≥0) ≤ 12 * L / (i * δ) := by
    have e : ((pt δ (i - h) : ℝ≥0) : ℝ) = ((i - h : ℕ) : ℝ) * δ := by
      rw [pt, NNReal.coe_mul, NNReal.coe_natCast]
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 : (i : ℝ) ≤ 2 * ((i - h : ℕ) : ℝ) := by exact_mod_cast (by omega : i ≤ 2 * (i - h))
    have h6 : (0 : ℝ) ≤ ((i - h : ℕ) : ℝ) := Nat.cast_nonneg _
    have h7 : (8 * (L : ℝ) - (4 * L - 2)) * i ≤ 12 * L * ((i - h : ℕ) : ℝ) := by nlinarith
    nlinarith
  calc _ ≤ c0⁻¹ * (2 / √i) * (12 * L / (i * δ)) := by
        apply mul_le_mul _ b2 _ (by positivity)
        · gcongr
        · apply div_nonneg _ (NNReal.coe_nonneg _); linarith
    _ = _ := by field_simp; ring

theorem hit_sum (hμ : IsC μ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℕ, 1 ≤ L →
    ∑ l ∈ Finset.Ico L (2 * L), μ (Hit (4 * l : ℝ) 1) ≤ ENNReal.ofReal (K * √L) := by
  have := hμ.prob
  obtain ⟨δ, hδ, _, hc⟩ := exists_calm hμ
  have hc0 : 0 < (upP μ δ).toReal := ENNReal.toReal_pos (upP_pos hμ hδ).ne' (measure_ne_top _ _)
  set c0 := (upP μ δ).toReal with hc0'
  have hδ' : (0 : ℝ) < δ := hδ
  refine ⟨2 * (2 / c0 + 96 / (c0 * δ)), by positivity, fun L hL => ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hsL : 0 < √(L : ℝ) := Real.sqrt_pos.2 hL0
  have hsL2 : √(L : ℝ) * √(L : ℝ) = L := Real.mul_self_sqrt hL0.le
  let D : ℕ → ℝ≥0∞ := fun i =>
    μ (low δ i ∩ {w | w.val (pt δ i) ∈ Ioo ((4 * L : ℝ) - 2) (8 * L)})
  have hD : ∀ N : ℕ, ∑ i ∈ Finset.range N, D i ≤
      ENNReal.ofReal ((2 / c0 + 96 / (c0 * δ)) * √L) := by
    intro N
    have s1 : ∑ i ∈ Finset.range L, D i ≤ ENNReal.ofReal (2 / c0 * √L) := by
      calc _ ≤ ∑ i ∈ Finset.range L, ENNReal.ofReal (c0⁻¹ * (1 / √((i : ℝ) + 1))) := by
            refine Finset.sum_le_sum fun i _ => (measure_mono inter_subset_left).trans
              ((low_real hμ hδ i).trans (ENNReal.ofReal_le_ofReal ?_))
            gcongr
            norm_num
        _ = ENNReal.ofReal (∑ i ∈ Finset.range L, c0⁻¹ * (1 / √((i : ℝ) + 1))) :=
            (ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity).symm
        _ ≤ _ := by
            apply ENNReal.ofReal_le_ofReal
            rw [← Finset.mul_sum]
            calc _ ≤ c0⁻¹ * (2 * √L) := by gcongr; exact sum_inv_sqrt L
              _ = _ := by field_simp
    have s2 : ∑ j ∈ Finset.range N, D (L + j) ≤ ENNReal.ofReal (96 / (c0 * δ) * √L) := by
      calc _ ≤ ∑ j ∈ Finset.range N, ENNReal.ofReal (24 * L / (c0 * δ) *
              (1 / (((L + j : ℕ) : ℝ) * √((L + j : ℕ) : ℝ)))) :=
            Finset.sum_le_sum fun j _ => low_window hμ hδ hL (Nat.le_add_right _ _)
        _ = ENNReal.ofReal (∑ j ∈ Finset.range N, 24 * L / (c0 * δ) *
              (1 / (((L + j : ℕ) : ℝ) * √((L + j : ℕ) : ℝ)))) :=
            (ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity).symm
        _ ≤ _ := by
            apply ENNReal.ofReal_le_ofReal
            rw [← Finset.mul_sum]
            have h4 : ∑ j ∈ Finset.range N, 1 / (((L + j : ℕ) : ℝ) * √((L + j : ℕ) : ℝ)) ≤ 4 / √L :=
              (sum_inv_three_halves hL N).trans (sub_le_self _ (by positivity))
            calc _ ≤ 24 * L / (c0 * δ) * (4 / √L) := by gcongr
              _ = 96 / (c0 * δ) * (√L * √L) / √L := by rw [hsL2]; field_simp; ring
              _ = _ := by field_simp
    calc _ ≤ ∑ i ∈ Finset.range (L + N), D i :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left _ _))
      _ = _ := Finset.sum_range_add D L N
      _ ≤ _ := by
          rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
          exact add_le_add s1 s2
  have hM : ∀ n : ℕ, ∑ l ∈ Finset.Ico L (2 * L), μ (HitB (n : ℝ≥0) (4 * l : ℝ) 1) ≤
      ENNReal.ofReal (2 * (2 / c0 + 96 / (c0 * δ)) * √L) := by
    intro n
    obtain ⟨N, hN⟩ := exists_nat_gt ((n : ℝ≥0) / δ + 1)
    refine (occupation hμ hδ hc hN L).trans ((mul_le_mul_right (hD N) 2).trans ?_)
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num), mul_assoc]
  have hlim : Tendsto (fun n : ℕ => ∑ l ∈ Finset.Ico L (2 * L), μ (HitB (n : ℝ≥0) (4 * l : ℝ) 1))
      atTop (𝓝 (∑ l ∈ Finset.Ico L (2 * L), μ (Hit (4 * l : ℝ) 1))) := by
    refine tendsto_finsetSum _ fun l _ => ?_
    rw [hit_eq_iUnion]
    exact tendsto_measure_iUnion_atTop fun a b hab => hitB_mono (by exact_mod_cast hab) _ _
  exact le_of_tendsto' hlim hM

/-- **The overshoot estimate.** -/
theorem hit_bound (hμ : IsC μ) :
    ∃ C : ℝ, ∀ n : ℕ, (n : ℝ) * (μ (Hit (n : ℝ) 1)).toReal ^ 2 ≤ C := by
  have := hμ.prob
  obtain ⟨K, hK, h⟩ := hit_sum hμ
  refine ⟨8 + 16 * K ^ 2, fun n => ?_⟩
  have hp1 : (μ (Hit (n : ℝ) 1)).toReal ≤ 1 :=
    ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have hp0 : 0 ≤ (μ (Hit (n : ℝ) 1)).toReal := ENNReal.toReal_nonneg
  rcases lt_or_ge n 8 with hn | hn
  · have : (n : ℝ) ≤ 8 := by exact_mod_cast hn.le
    nlinarith [sq_nonneg K, pow_le_one₀ hp0 hp1 (n := 2), sq_nonneg (μ (Hit (n : ℝ) 1)).toReal]
  · let L := n / 8
    have hL : 1 ≤ L := by omega
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    have h1 := h L hL
    have h2 : (L : ℝ≥0∞) * μ (Hit (n : ℝ) 1) ≤ ENNReal.ofReal (K * √L) := by
      refine le_trans ?_ h1
      have hcard : (Finset.Ico L (2 * L)).card = L := by simp; omega
      calc _ = ∑ l ∈ Finset.Ico L (2 * L), μ (Hit (n : ℝ) 1) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun l hl => by
            have hl' := Finset.mem_Ico.1 hl
            apply hit_anti hμ _ _ zero_le_one
            · have : (1 : ℝ) ≤ l := by exact_mod_cast hL.trans hl'.1
              linarith
            · exact_mod_cast (by omega : 4 * l ≤ n)
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h3
    set p := (μ (Hit (n : ℝ) 1)).toReal
    have hsL2 : √(L : ℝ) ^ 2 = L := Real.sq_sqrt hL0.le
    have h4 : (L * p) ^ 2 ≤ K ^ 2 * L := by
      calc _ ≤ (K * √L) ^ 2 := by gcongr
        _ = _ := by rw [mul_pow, hsL2]
    have h5 : L * p ^ 2 ≤ K ^ 2 := by
      have : L * (L * p ^ 2) ≤ L * K ^ 2 := by nlinarith
      exact le_of_mul_le_mul_left this hL0
    have h6 : (n : ℝ) ≤ 16 * L := by exact_mod_cast (by omega : n ≤ 16 * L)
    nlinarith [mul_le_mul_of_nonneg_right h6 (sq_nonneg p)]

end CriticalFK.P143
