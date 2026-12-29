import CriticalFK.P435Scale
import CriticalFK.P438Dil

/-! P435, second cut, part 24: the bound of Q8 for all lengths, and the functional of Q8 is bounded by the two integrals of its weights. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open CriticalFK.S41 (len bank moveStart D2 D3 sideLens beadBy setLen noise beadShape rate)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435

/-- The shape of `D_3`, weighted. -/
def nu3 : Measure HField := (noise.map (beadShape 2 3)).withDensity fun h => len 2 .left h ^ rate 2 3

instance : IsFiniteMeasure nu3 := ⟨by
  have h3 := P280.Q3_lengths_of S41.beadWeight (Or.inr rfl) 2 P291.near_two .left
  rw [weight3] at h3
  unfold nu3
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_map' ((P281.measurable_len 2 _).pow_const _).aemeasurable (P281.aem_shape 2 3)]
  exact h3.2.2.1⟩

/-- The ratio of the two lengths. -/
def rat (h : HField) : ℝ := (len 2 .right h).toReal / (len 2 .left h).toReal
theorem measurable_rat : Measurable rat := (meas_rl .right).div (meas_rl .left)

theorem by_ratio {f : ℝ} (hf : 0 < f) {B : Set ℝ} (hB : MeasurableSet B) :
    beadBy 2 3 .left f {h | (len 2 .right h).toReal ∈ B} = ENNReal.ofReal (f ^ (-(3 / 2) : ℝ)) * nu3 {h | f * rat h ∈ B} := by
  have mS : MeasurableSet {h : HField | (len 2 .right h).toReal ∈ B} := (meas_rl .right) hB
  have mS' : MeasurableSet {h : HField | f * rat h ∈ B} := (measurable_const.mul measurable_rat) hB
  have mw : Measurable fun h => len 2 .left h ^ rate 2 3 := (P281.measurable_len 2 .left).pow_const _
  have h3 := P280.Q3_lengths_of S41.beadWeight (Or.inr rfl) 2 P291.near_two .left
  rw [weight3] at h3
  have hs : ∀ᵐ h ∂noise.map (beadShape 2 3), 0 < len 2 .left h ∧ len 2 .left h < ⊤ :=
    (ae_map_iff (P281.aem_shape 2 3) ((measurableSet_lt measurable_const (P281.measurable_len 2 .left)).inter
      (measurableSet_lt (P281.measurable_len 2 .left) measurable_const))).2 h3.1
  rw [← lintegral_indicator_one mS, lintegral_beadBy 3 .left f (measurable_one.indicator mS)]
  have e1 : ENNReal.ofReal (2 / 2 * f ^ (-1 - rate 2 3)) = ENNReal.ofReal (f ^ (-(3 / 2) : ℝ)) := by rw [rate3]; norm_num
  rw [e1]; congr 1
  unfold nu3
  rw [withDensity_apply _ mS', ← lintegral_indicator mS']
  refine lintegral_congr_ae (hs.mono fun h ⟨a1, a2⟩ => ?_)
  have hL : 0 < (len 2 .left h).toReal := ENNReal.toReal_pos a1.ne' a2.ne
  have e2 : (len 2 .right (setLen 2 .left f h)).toReal = f * rat h := by
    unfold setLen
    rw [P438.len_shift, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, div_self two_ne_zero, one_mul, Real.exp_log (div_pos hf hL)]
    unfold rat; field_simp
  show len 2 .left h ^ rate 2 3 * {h : HField | (len 2 .right h).toReal ∈ B}.indicator 1 (setLen 2 .left f h) = _
  by_cases hh : f * rat h ∈ B
  · rw [indicator_of_mem (show setLen 2 .left f h ∈ {h : HField | (len 2 .right h).toReal ∈ B} from by show _ ∈ B; rw [e2]; exact hh),
      indicator_of_mem (show h ∈ {h : HField | f * rat h ∈ B} from hh)]
    simp
  · rw [indicator_of_notMem (show setLen 2 .left f h ∉ {h : HField | (len 2 .right h).toReal ∈ B} from by show _ ∉ B; rw [e2]; exact hh),
      indicator_of_notMem (show h ∉ {h : HField | f * rat h ∈ B} from hh), mul_zero]

/-- The ratio has a tail of order `1/x`. -/
theorem rat_tail (h8 : CriticalFK.S41.Q8_bound) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → nu3 {h | x ≤ rat h} ≤ ENNReal.ofReal (C / x) := by
  obtain ⟨C, hC⟩ := h8 1 2 one_pos one_lt_two
  set D := max C 0 with hD
  have hD0 : 0 ≤ D := le_max_right _ _
  have k1 : ∀ k : ℕ, nu3 {h | (2 : ℝ) ^ k ≤ rat h ∧ rat h ≤ 2 ^ (k + 1)} ≤ ENNReal.ofReal (D * (1 / 2) ^ k) := fun k => by
    set f : ℝ := (1 / 2) ^ k with hf
    have f0 : 0 < f := by positivity
    have f1 : f ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h1 := hC f ⟨f0, f1⟩
    rw [show {h | (sideLens 2 h).2 ∈ Icc (1 : ℝ) 2} = {h | (len 2 .right h).toReal ∈ Icc (1 : ℝ) 2} from rfl, by_ratio f0 measurableSet_Icc,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add f0] at h1
    have e : ((1 / 2 : ℝ) + -(3 / 2)) = -1 := by norm_num
    rw [e, Real.rpow_neg_one] at h1
    have h2 : {h | (2 : ℝ) ^ k ≤ rat h ∧ rat h ≤ 2 ^ (k + 1)} ⊆ {h | f * rat h ∈ Icc (1 : ℝ) 2} := fun h ⟨a1, a2⟩ => by
      have hfk : f * 2 ^ k = 1 := by rw [hf, ← mul_pow]; norm_num
      constructor
      · rw [← hfk]; exact mul_le_mul_of_nonneg_left a1 f0.le
      · calc f * rat h ≤ f * 2 ^ (k + 1) := mul_le_mul_of_nonneg_left a2 f0.le
          _ = 2 := by rw [pow_succ, ← mul_assoc, hfk, one_mul]
    calc nu3 _ ≤ nu3 {h | f * rat h ∈ Icc (1 : ℝ) 2} := measure_mono h2
      _ = ENNReal.ofReal f * (ENNReal.ofReal f⁻¹ * nu3 {h | f * rat h ∈ Icc (1 : ℝ) 2}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul f0.le, mul_inv_cancel₀ f0.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal f * ENNReal.ofReal C := by gcongr
      _ ≤ ENNReal.ofReal (D * f) := by
          rw [mul_comm D, ENNReal.ofReal_mul f0.le]; gcongr; exact le_max_left _ _
  have k2 : ∀ K : ℕ, nu3 {h | (2 : ℝ) ^ K ≤ rat h} ≤ ENNReal.ofReal (2 * D * (1 / 2) ^ K) := fun K => by
    have hs : {h | (2 : ℝ) ^ K ≤ rat h} ⊆ ⋃ j : ℕ, {h | (2 : ℝ) ^ (K + j) ≤ rat h ∧ rat h ≤ 2 ^ (K + j + 1)} := fun h hh => by
      have hh : (2 : ℝ) ^ K ≤ rat h := hh
      obtain ⟨n, n1, n2⟩ := exists_nat_pow_near (le_trans (one_le_pow₀ (by norm_num)) hh) (one_lt_two (α := ℝ))
      have hKn : K ≤ n := by
        by_contra hlt; push Not at hlt
        have : (2 : ℝ) ^ (n + 1) ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hlt
        linarith
      refine mem_iUnion.2 ⟨n - K, ?_⟩
      show (2 : ℝ) ^ (K + (n - K)) ≤ _ ∧ _ ≤ (2 : ℝ) ^ (K + (n - K) + 1)
      rw [Nat.add_sub_cancel' hKn]; exact ⟨n1, n2.le⟩
    refine (measure_mono hs).trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun j => k1 (K + j)).trans ?_))
    have e : ∀ j : ℕ, D * (1 / 2) ^ (K + j) = (D * (1 / 2) ^ K) * (1 / 2) ^ j := fun j => by rw [pow_add]; ring
    simp only [e]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) ((summable_geometric_two).mul_left _), tsum_mul_left, tsum_geometric_two]
    exact ENNReal.ofReal_le_ofReal (by rw [mul_comm _ (2 : ℝ), mul_assoc])
  set N := (nu3 univ).toReal
  refine ⟨4 * D + N, by positivity, fun x hx => ?_⟩
  rcases le_or_gt 1 x with h1 | h1
  · obtain ⟨n, n1, n2⟩ := exists_nat_pow_near h1 (one_lt_two (α := ℝ))
    refine (measure_mono fun h (hh : x ≤ rat h) => n1.trans hh).trans ((k2 n).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [le_div_iff₀ hx]
    have h2 : (1 / 2 : ℝ) ^ n * x ≤ 2 := by
      have : (1 / 2 : ℝ) ^ n * 2 ^ (n + 1) = 2 := by rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
      calc _ ≤ (1 / 2 : ℝ) ^ n * 2 ^ (n + 1) := by gcongr
        _ = 2 := this
    have : 2 * D * (1 / 2) ^ n * x = 2 * D * ((1 / 2) ^ n * x) := by ring
    rw [this]
    have h3 : 0 ≤ N := ENNReal.toReal_nonneg
    nlinarith
  · refine (measure_mono (subset_univ _)).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top nu3 univ)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hx]
    have h3 : 0 ≤ N := ENNReal.toReal_nonneg
    show N * x ≤ _
    nlinarith

/-- **The bound of Q8 for all lengths.** -/
theorem q8_all (h8 : CriticalFK.S41.Q8_bound) {a : ℝ} (ha : 0 < a) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : ℝ, 0 < f →
    ENNReal.ofReal (f ^ (1 / 2 : ℝ)) * beadBy 2 3 .left f {h | a ≤ (len 2 .right h).toReal} ≤ C := by
  obtain ⟨C, hC, h⟩ := rat_tail h8
  refine ⟨ENNReal.ofReal (C / a), ENNReal.ofReal_ne_top, fun f hf => ?_⟩
  have e := by_ratio hf (measurableSet_Ici (a := a))
  have e2 : {h : HField | f * rat h ∈ Ici a} = {h | a / f ≤ rat h} := by
    ext k; show a ≤ f * rat k ↔ a / f ≤ rat k
    rw [div_le_iff₀ hf, mul_comm]
  rw [e2] at e
  rw [show {h : HField | a ≤ (len 2 .right h).toReal} = {h | (len 2 .right h).toReal ∈ Ici a} from rfl, e, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_add hf]
  calc _ ≤ ENNReal.ofReal (f ^ ((1 / 2 : ℝ) + -(3 / 2))) * ENNReal.ofReal (C / (a / f)) := by gcongr; exact h _ (div_pos ha hf)
    _ = ENNReal.ofReal (C / a) := by
        rw [← ENNReal.ofReal_mul (by positivity), show ((1 / 2 : ℝ) + -(3 / 2)) = -1 by norm_num, Real.rpow_neg_one]
        congr 1; field_simp

variable (w₁ : Win) {B : HField → ℝ≥0∞} {b : ℝ≥0∞}

theorem measurable_Wt (hB : Measurable B) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) : Measurable (Wt w₁ B ψ) := by
  have mI : MeasurableSet {q : HField × ℝ | q.2 ∈ Ioo 0 (len 2 .right q.1).toReal} :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd ((meas_rl .right).comp measurable_fst))
  have m1 := ((meas_mv w₁ hB).mul (hψ.comp (((meas_rl .right).comp measurable_fst).sub measurable_snd))).indicator mI
  refine (congrArg Measurable (funext fun h => ?_)).mp (m1.lintegral_prod_right' (ν := (volume : Measure ℝ)))
  unfold Wt
  rw [← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ Ioo 0 (len 2 .right h).toReal
  · rw [indicator_of_mem ht, indicator_of_mem (show (h, t) ∈ {q : HField × ℝ | q.2 ∈ Ioo 0 (len 2 .right q.1).toReal} from ht)]; rfl
  · rw [indicator_of_notMem ht, indicator_of_notMem (show (h, t) ∉ {q : HField × ℝ | q.2 ∈ Ioo 0 (len 2 .right q.1).toReal} from ht)]

theorem Wt_le (hb : ∀ g, B g ≤ b) (hb0 : b ≠ ⊤) (ψ : ℝ → ℝ≥0∞) (h : HField) : Wt w₁ B ψ h ≤
    (w₁.sup * b * ∫⁻ m in Ioi 0, ψ m) * {h : HField | w₁.lo ≤ (len 2 .right h).toReal}.indicator 1 h := by
  set R := (len 2 .right h).toReal with hR
  by_cases hh : w₁.lo ≤ R
  · rw [indicator_of_mem (show h ∈ {h : HField | w₁.lo ≤ (len 2 .right h).toReal} from hh), Pi.one_apply, mul_one]
    have hc : (w₁.sup : ℝ≥0∞) * b ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hb0
    unfold Wt
    calc _ ≤ ∫⁻ t in Ioo 0 R, (w₁.sup * b) * ψ (R - t) := lintegral_mono fun t => mul_le_mul' (mul_le_mul' (w₁.le _) (hb _)) le_rfl
      _ = (w₁.sup * b) * ∫⁻ t in Ioo 0 R, ψ (R - t) := lintegral_const_mul' _ _ hc
      _ ≤ _ := by
        refine mul_le_mul_right ?_ _
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi, ← lintegral_sub_left_eq_self (fun m => (Ioi (0 : ℝ)).indicator (fun m => ψ m) m) R]
        refine lintegral_mono fun t => ?_
        by_cases ht : t ∈ Ioo 0 R
        · rw [indicator_of_mem ht, indicator_of_mem (show R - t ∈ Ioi (0 : ℝ) from sub_pos.2 ht.2)]
        · rw [indicator_of_notMem ht]; exact zero_le
  · push Not at hh
    refine le_of_eq_of_le ?_ zero_le
    unfold Wt
    refine (setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_).trans lintegral_zero
    have : w₁.fn (ENNReal.ofReal t) = 0 := w₁.big (fun hx => absurd (hx.1.trans_lt ht.2) (not_lt.2 hh.le)) ht.1
    show _ * _ * _ = 0
    rw [this, zero_mul, zero_mul]

/-- **The functional of Q8 is bounded.** -/
theorem UU_le (h8 : CriticalFK.S41.Q8_bound) (hB : Measurable B) (hb : ∀ g, B g ≤ b) (hb0 : b ≠ ⊤) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (l : ℝ) (_ : 0 < l) (κ ψ : ℝ → ℝ≥0∞), Measurable κ → Measurable ψ →
    UU w₁ B l κ ψ ≤ C * (∫⁻ x in Ioi 0, κ x) * ∫⁻ m in Ioi 0, ψ m := by
  obtain ⟨C, hC, h⟩ := q8_all h8 w₁.lo_pos
  refine ⟨w₁.sup * b * C, ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hb0) hC, fun l hl κ ψ hκ hψ => ?_⟩
  set D := (w₁.sup : ℝ≥0∞) * b * ∫⁻ m in Ioi 0, ψ m with hD
  have mS : MeasurableSet {h : HField | w₁.lo ≤ (len 2 .right h).toReal} := measurableSet_le measurable_const (meas_rl .right)
  let c : ℝ → ℝ≥0∞ := fun f => ENNReal.ofReal l⁻¹ * (ENNReal.ofReal (f ^ (1 / 2 : ℝ)) * κ (f / l))
  have mc : Measurable c := measurable_const.mul ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul (hκ.comp (measurable_id.div_const _)))
  have m1 : Measurable fun h => c (len 2 .left h).toReal * Wt w₁ B ψ h := (mc.comp (meas_rl .left)).mul (measurable_Wt w₁ hB hψ)
  have mκ : Measurable fun f : ℝ => (Ioi (0 : ℝ)).indicator κ (f / l) := (hκ.indicator measurableSet_Ioi).comp (measurable_id.div_const _)
  have e1 : ∫⁻ f in Ioi 0, κ (f / l) = ENNReal.ofReal l * ∫⁻ x in Ioi 0, κ x := by
    have h1 : ∫⁻ f in Ioi 0, κ (f / l) = ∫⁻ f, (Ioi (0 : ℝ)).indicator κ (l⁻¹ * f) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun f => ?_
      have e : l⁻¹ * f = f / l := by ring
      by_cases hf : 0 < f
      · rw [indicator_of_mem (show f ∈ Ioi (0 : ℝ) from hf), e, indicator_of_mem (show f / l ∈ Ioi (0 : ℝ) from div_pos hf hl)]
      · rw [indicator_of_notMem (show f ∉ Ioi (0 : ℝ) from hf), e, indicator_of_notMem (show f / l ∉ Ioi (0 : ℝ) from fun h => hf ((div_pos_iff_of_pos_right hl).1 h))]
    rw [h1, ← lintegral_map (hκ.indicator measurableSet_Ioi) (measurable_const_mul _), Real.map_volume_mul_left (inv_ne_zero hl.ne'), inv_inv,
      lintegral_smul_measure, abs_of_pos hl, lintegral_indicator measurableSet_Ioi]; rfl
  show ∫⁻ h, c (len 2 .left h).toReal * Wt w₁ B ψ h ∂D3 ≤ _
  rw [split3 .left m1]
  have key : ∀ f ∈ Ioi (0 : ℝ), ∫⁻ h, c (len 2 .left h).toReal * Wt w₁ B ψ h ∂beadBy 2 3 .left f ≤ (ENNReal.ofReal l⁻¹ * (D * C)) * κ (f / l) := fun f hf => by
    have hf : 0 < f := hf
    calc _ = ∫⁻ h, c f * Wt w₁ B ψ h ∂beadBy 2 3 .left f := lintegral_congr_ae ((lens_eq3 .left hf).mono fun h hh => by
            simp only [hh, ENNReal.toReal_ofReal hf.le])
      _ = c f * ∫⁻ h, Wt w₁ B ψ h ∂beadBy 2 3 .left f := lintegral_const_mul _ (measurable_Wt w₁ hB hψ)
      _ ≤ c f * (D * beadBy 2 3 .left f {h : HField | w₁.lo ≤ (len 2 .right h).toReal}) := by
          refine mul_le_mul_right ((lintegral_mono (Wt_le w₁ hb hb0 ψ)).trans ?_) _
          rw [lintegral_const_mul _ (measurable_one.indicator mS), lintegral_indicator_one mS]
      _ = (ENNReal.ofReal l⁻¹ * (D * (ENNReal.ofReal (f ^ (1 / 2 : ℝ)) * beadBy 2 3 .left f {h : HField | w₁.lo ≤ (len 2 .right h).toReal}))) * κ (f / l) := by
          show ENNReal.ofReal l⁻¹ * (ENNReal.ofReal (f ^ (1 / 2 : ℝ)) * κ (f / l)) * _ = _
          ring
      _ ≤ _ := by gcongr; exact h f hf
  refine (setLIntegral_mono' measurableSet_Ioi key).trans ?_
  have m2 : Measurable fun f : ℝ => κ (f / l) := hκ.comp (measurable_id.div_const _)
  rw [lintegral_const_mul _ m2, e1]
  have : ENNReal.ofReal l⁻¹ * ENNReal.ofReal l = 1 := by rw [← ENNReal.ofReal_mul (inv_pos.2 hl).le, inv_mul_cancel₀ hl.ne', ENNReal.ofReal_one]
  calc _ = (ENNReal.ofReal l⁻¹ * ENNReal.ofReal l) * (D * C * ∫⁻ x in Ioi 0, κ x) := by ring
    _ = D * C * ∫⁻ x in Ioi 0, κ x := by rw [this, one_mul]
    _ ≤ _ := by rw [hD]; exact le_of_eq (by ring)

end CriticalFK.P435
