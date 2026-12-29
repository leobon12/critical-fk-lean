import CriticalFK.P1906Rare
import CriticalFK.P1906Likely
import CriticalFK.P1836Weights
import CriticalFK.P1835

/-! P2131: the mean of the inverse weight of the marked loop, on the event that it is longer than M times the unit, is of order 1/M, uniformly in
the size (`free_tail`, `unit_tail`). By `P1836.stage_mean` this bounds the number of very long loops. The exponential factors of the weight and of the density of the
marked perimeter cancel. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2131
open S03 S48 I01 P1836

/-- **The inverse weight.** -/
theorem inv_heft : ∃ C : ℝ, 0 < C ∧ ∀ (P : ℝ) (k l : ℕ), Real.exp 1 ≤ P → (16 : ℝ) ≤ k → centralWindow k l →
    0 < heft P k l ∧ (heft P k l)⁻¹ ≤ C * max 1 ((k : ℝ) / P) ^ 2 * (P / k) ^ 5 * Real.exp ((k : ℝ) / P + P / k) := by
  obtain ⟨-, -, ⟨C₁, C₂, h1, h2, hf⟩, -⟩ := P483.disk_bounds
  refine ⟨Real.pi ^ 4 * C₂ ^ 2 * 3, by have := Real.pi_pos; positivity, fun P k l hP hk hw => ?_⟩
  have hpi := Real.pi_pos
  have hP1 : 1 < P := lt_of_lt_of_le (by linarith [Real.add_one_lt_exp (one_ne_zero : (1:ℝ) ≠ 0)]) hP
  have hP0 : 0 < P := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨w1, w2⟩ := P1906.mid_bounds hw hk
  have hl0 : (0 : ℝ) < l := by linarith
  have hL : 1 ≤ Real.log P := by rw [Real.le_log_iff_exp_le hP0]; exact hP
  set y := max 1 ((k : ℝ) / P) with hy
  have y1 : 1 ≤ y := le_max_left _ _
  have y2 : (k : ℝ) ≤ y * P := by rw [← div_le_iff₀ hP0]; exact le_max_right _ _
  have fk := P659.f_pos k
  have fl := P659.f_pos l
  have hu := unitOf_pos hP1
  -- the logarithms
  have hlog : ∀ (m : ℕ) (a : ℝ), 1 ≤ a → (m : ℝ) + 2 ≤ a * (y * P) → Real.log (m + 2) ≤ a * y * Real.log P := by
    intro m a ha hm
    have h3 : Real.log (m + 2) ≤ Real.log (a * y) + Real.log P := by
      rw [← Real.log_mul (by positivity) hP0.ne']
      exact Real.log_le_log (by positivity) (by rw [mul_assoc]; exact hm)
    have h4 := Real.log_le_sub_one_of_pos (show 0 < a * y by positivity)
    have h5 : 1 ≤ a * y := one_le_mul_of_one_le_of_one_le ha y1
    nlinarith
  have g1 : f k ≤ C₂ * (2 * y * Real.log P) / (k : ℝ) ^ 2 := by
    refine (hf k).2.trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hlog k 2 one_le_two ?_) h2.le) (by positivity) ?_)
    · nlinarith
    · gcongr; linarith
  have g2 : f l ≤ C₂ * (3 * y * Real.log P) / ((k : ℝ) / 2) ^ 2 := by
    refine (hf l).2.trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hlog l 3 (by norm_num) ?_) h2.le) (by positivity) ?_)
    · nlinarith
    · gcongr; linarith
  have e : heft P k l = unitOf P * ((k + l) * Real.exp (-((k : ℝ) / P) - P / k) / (f k * f l)) :=
    ite_eq_left ⟨by exact_mod_cast hk0, hw⟩
  refine ⟨by rw [e]; positivity, ?_⟩
  rw [e]
  have e2 : (unitOf P * ((k + l) * Real.exp (-((k : ℝ) / P) - P / k) / (f k * f l)))⁻¹ =
      f k * f l * Real.pi ^ 4 * P ^ 5 / (32 * Real.log P ^ 2 * (k + l)) * Real.exp ((k : ℝ) / P + P / k) := by
    have h3 : Real.exp (-((k : ℝ) / P) - P / k) = (Real.exp ((k : ℝ) / P + P / k))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    rw [h3, unitOf]
    field_simp
  rw [e2]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h3 : f k * f l ≤ (C₂ * (2 * y * Real.log P) / (k : ℝ) ^ 2) * (C₂ * (3 * y * Real.log P) / ((k : ℝ) / 2) ^ 2) :=
    mul_le_mul g1 g2 fl.le (by positivity)
  calc _ ≤ (C₂ * (2 * y * Real.log P) / (k : ℝ) ^ 2) * (C₂ * (3 * y * Real.log P) / ((k : ℝ) / 2) ^ 2) * Real.pi ^ 4 * P ^ 5 / (32 * Real.log P ^ 2 * k) := by
        gcongr
        linarith
    _ = Real.pi ^ 4 * C₂ ^ 2 * (24 / 32) * y ^ 2 * (P / k) ^ 5 := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

/-- The inverse weight above the level M. -/
def longInv (P M : ℝ) (p : ℕ × ℕ) : ℝ≥0∞ := if M * P ≤ p.1 ∧ centralWindow p.1 p.2 then ENNReal.ofReal (heft P p.1 p.2)⁻¹ else 0

theorem square_tail {a : ℝ} (ha : 1 ≤ a) : ∑' k : ℕ, (if a ≤ k then ENNReal.ofReal (1 / (k : ℝ) ^ 2) else 0) ≤ ENNReal.ofReal (2 / a) := by
  have ha0 : 0 < a := by linarith
  have hc : 0 < ⌈a⌉₊ := Nat.ceil_pos.2 ha0
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := sum_Ioo_inv_sq_le (α := ℝ) (⌈a⌉₊ - 1) N
  have h2 : (((⌈a⌉₊ - 1 : ℕ) : ℝ) + 1) = ⌈a⌉₊ := by rw [Nat.cast_sub hc]; push_cast; ring
  rw [h2] at h1
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Ioo (⌈a⌉₊ - 1) N) (fun k hk => ?_) fun k _ _ => by positivity).trans
    ((Finset.sum_le_sum fun k _ => by rw [one_div]).trans (h1.trans (div_le_div_of_nonneg_left zero_le_two ha0 (Nat.le_ceil a))))
  rw [Finset.mem_filter, Finset.mem_range] at hk
  have := Nat.ceil_le.2 hk.2
  exact Finset.mem_Ioo.2 ⟨by omega, hk.1⟩

/-- One pair of perimeters: density times inverse weight. -/
theorem one_pair {C : ℝ} (hC : 0 < C) (hh : ∀ (P : ℝ) (k l : ℕ), Real.exp 1 ≤ P → (16 : ℝ) ≤ k → centralWindow k l →
    0 < heft P k l ∧ (heft P k l)⁻¹ ≤ C * max 1 ((k : ℝ) / P) ^ 2 * (P / k) ^ 5 * Real.exp ((k : ℝ) / P + P / k)) {P M : ℝ}
    (hP : Real.exp 1 ≤ P) (hP16 : 16 ≤ P) (hM : 1 ≤ M) {k l : ℕ} (h : M * P ≤ k) (hc : centralWindow k l) :
    perimeterDensity P k * (heft P k l)⁻¹ ≤ C * P / M * (1 / (k : ℝ) ^ 2) := by
  have hP0 : 0 < P := by linarith
  have hM0 : 0 < M := by linarith
  have hk : P ≤ k := le_trans (by nlinarith) h
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨-, a2⟩ := hh P k l hP (hP16.trans hk) hc
  have hy : max 1 ((k : ℝ) / P) = k / P := max_eq_right (by rwa [le_div_iff₀ hP0, one_mul])
  rw [hy] at a2
  calc _ ≤ perimeterDensity P k * (C * ((k : ℝ) / P) ^ 2 * (P / k) ^ 5 * Real.exp ((k : ℝ) / P + P / k)) :=
        mul_le_mul_of_nonneg_left a2 (P659.density_nonneg _ _)
    _ = C * ((k : ℝ) / P) ^ 2 * (P / k) ^ 5 / P := by
        have e : Real.exp (-((k : ℝ) / P) - P / k) * Real.exp ((k : ℝ) / P + P / k) = 1 := by
          rw [← Real.exp_add, show -((k : ℝ) / P) - P / k + ((k : ℝ) / P + P / k) = 0 by ring, Real.exp_zero]
        rw [perimeterDensity, ite_eq_left ⟨hP0, by exact_mod_cast hk0⟩]
        calc _ = C * ((k : ℝ) / P) ^ 2 * (P / k) ^ 5 / P * (Real.exp (-((k : ℝ) / P) - P / k) * Real.exp ((k : ℝ) / P + P / k)) := by ring
          _ = _ := by rw [e, mul_one]
    _ = C * P / k * P * (1 / (k : ℝ) ^ 2) := by field_simp
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hk0 hM0]
        have := mul_le_mul_of_nonneg_left h (show 0 ≤ C * P by positivity)
        linarith

theorem pair_int (p : ℕ × ℕ) (a : ℝ≥0∞) (F : P191.CutCode → ℝ≥0∞) :
    ∫⁻ c, F c ∂(a • (ringFillings p.1 p.2).map (Sigma.mk p) : Measure P191.CutCode) = a * ∫⁻ q, F ⟨p, q⟩ ∂ringFillings p.1 p.2 := by
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map .of_discrete .of_discrete]

/-- The unnormalized law of the codes. -/
def rawCode (P : ℝ) : Measure P191.CutCode := Measure.sum fun p : ℕ × ℕ => if 0 < p.1 ∧ centralWindow p.1 p.2 then
      ENNReal.ofReal (perimeterDensity P p.1 * ringKernel p.1 p.2) • (ringFillings p.1 p.2).map (Sigma.mk p) else 0

theorem raw_mass {P : ℝ} (hP0 : 0 < P) {a : ℝ≥0∞} (hw : a ≤ ∑' p : ℕ × ℕ, if (P ≤ p.1 ∧ (p.1:ℝ) ≤ 2*P) ∧ centralWindow p.1 p.2 then
      ENNReal.ofReal (perimeterDensity P p.1 * ringKernel p.1 p.2) else 0) : a ≤ rawCode P univ := by
  refine hw.trans ?_
  rw [rawCode, Measure.sum_apply _ .univ]
  refine ENNReal.tsum_le_tsum fun p => ?_
  by_cases h1 : (P ≤ p.1 ∧ (p.1:ℝ) ≤ 2*P) ∧ centralWindow p.1 p.2
  · have h2 : 0 < p.1 ∧ centralWindow p.1 p.2 := ⟨by exact_mod_cast hP0.trans_le h1.1.1, h1.2⟩
    rw [ite_eq_left h1, ite_eq_left h2]
    have := P660.ring_prob p.1 p.2
    rw [Measure.smul_apply, Measure.map_apply .of_discrete .univ, preimage_univ, measure_univ, smul_eq_mul, mul_one]
  · rw [ite_eq_right h1]; exact zero_le

/-- One term of the mean. -/
theorem one_term {C : ℝ} (hC : 0 < C) (hh : ∀ (P : ℝ) (k l : ℕ), Real.exp 1 ≤ P → (16 : ℝ) ≤ k → centralWindow k l →
    0 < heft P k l ∧ (heft P k l)⁻¹ ≤ C * max 1 ((k : ℝ) / P) ^ 2 * (P / k) ^ 5 * Real.exp ((k : ℝ) / P + P / k)) {P M : ℝ}
    (hP : Real.exp 1 ≤ P) (hP16 : 16 ≤ P) (hM : 1 ≤ M) {θ : ℝ≥0∞} {D : Set P191.CutCode}
    (hD : ∀ p : ℕ × ℕ, P ≤ p.1 → ringFillings p.1 p.2 {q | (⟨p, q⟩ : P191.CutCode) ∈ D} ≤ θ) (p : ℕ × ℕ) :
    ∫⁻ c, D.indicator (fun c => longInv P M c.1) c ∂(if 0 < p.1 ∧ centralWindow p.1 p.2 then
      ENNReal.ofReal (perimeterDensity P p.1 * ringKernel p.1 p.2) • (ringFillings p.1 p.2).map (Sigma.mk p) else 0 : Measure P191.CutCode) ≤
      ENNReal.ofReal (C * P / M) * θ * ((if M * P ≤ p.1 then ENNReal.ofReal (1 / (p.1 : ℝ) ^ 2) else 0) * ENNReal.ofReal (ringKernel p.1 p.2)) := by
  have hP0 : 0 < P := by linarith
  have hM0 : 0 < M := by linarith
  by_cases h1 : 0 < p.1 ∧ centralWindow p.1 p.2
  swap
  · rw [ite_eq_right h1, lintegral_zero_measure]; exact zero_le
  rw [ite_eq_left h1, pair_int]
  have e : ∀ q, D.indicator (fun c => longInv P M c.1) (⟨p, q⟩ : P191.CutCode) =
      ({q | (⟨p, q⟩ : P191.CutCode) ∈ D}).indicator (fun _ => longInv P M p) q := fun q => rfl
  simp_rw [e]
  rw [lintegral_indicator_const .of_discrete]
  by_cases h : M * P ≤ p.1
  swap
  · have h0 : longInv P M p = 0 := ite_eq_right fun h' => h h'.1
    rw [h0, zero_mul, mul_zero]; exact zero_le
  have hr : 0 ≤ ringKernel p.1 p.2 := P85.ringKernel_nonneg _ _
  have h0 : longInv P M p = ENNReal.ofReal (heft P p.1 p.2)⁻¹ := ite_eq_left ⟨h, h1.2⟩
  have hd := mul_le_mul_of_nonneg_right (one_pair hC hh hP hP16 hM h h1.2) hr
  have hk : P ≤ p.1 := le_trans (by nlinarith) h
  rw [h0, ite_eq_left h]
  calc _ ≤ ENNReal.ofReal (perimeterDensity P p.1 * ringKernel p.1 p.2) * (ENNReal.ofReal (heft P p.1 p.2)⁻¹ * θ) := by gcongr; exact hD p hk
    _ = ENNReal.ofReal (perimeterDensity P p.1 * (heft P p.1 p.2)⁻¹ * ringKernel p.1 p.2) * θ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (P659.density_nonneg _ _) hr), mul_right_comm (perimeterDensity P p.1)]
    _ ≤ ENNReal.ofReal (C * P / M * (1 / (p.1 : ℝ) ^ 2) * ringKernel p.1 p.2) * θ := mul_le_mul_left (ENNReal.ofReal_le_ofReal hd) θ
    _ = _ := by
        rw [mul_assoc (C * P / M), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (p.1 : ℝ) ^ 2)]
        ring

/-- **The mean over the codes** of an event D whose conditional chance is at most θ for long perimeters. -/
theorem code_mean : ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℝ in atTop, ∀ M : ℝ, 1 ≤ M → ∀ (θ : ℝ≥0∞) (D : Set P191.CutCode),
    (∀ p : ℕ × ℕ, P ≤ p.1 → ringFillings p.1 p.2 {q | (⟨p, q⟩ : P191.CutCode) ∈ D} ≤ θ) →
      ∫⁻ c, D.indicator (fun c => longInv P M c.1) c ∂mixedCode P ≤ ENNReal.ofReal (C / M) * θ := by
  obtain ⟨C, hC, hh⟩ := inv_heft
  have he : 0 < Real.exp (-3) / 2 := by positivity
  refine ⟨(Real.exp (-3) / 2)⁻¹ * (4 * C), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1), eventually_ge_atTop 16, eventually_ge_atTop 1, P1161.window_lower] with P hP hP16 hP1 hw M hM θ D hD
  have hP0 : 0 < P := by linarith
  have hM0 : 0 < M := by linarith
  change ∫⁻ c, D.indicator (fun c => longInv P M c.1) c ∂((rawCode P univ)⁻¹ • rawCode P) ≤ _
  rw [lintegral_smul_measure, smul_eq_mul]
  have hsum : ∫⁻ c, D.indicator (fun c => longInv P M c.1) c ∂rawCode P ≤ ENNReal.ofReal (4 * C / M) * θ := by
    rw [rawCode, lintegral_sum_measure]
    calc _ ≤ ∑' p : ℕ × ℕ, ENNReal.ofReal (C * P / M) * θ * ((if M * P ≤ p.1 then ENNReal.ofReal (1 / (p.1 : ℝ) ^ 2) else 0) * ENNReal.ofReal (ringKernel p.1 p.2)) :=
          ENNReal.tsum_le_tsum fun p => one_term hC hh hP hP16 hM hD p
      _ = ENNReal.ofReal (C * P / M) * θ * ((∑' k : ℕ, if M * P ≤ k then ENNReal.ofReal (1 / (k : ℝ) ^ 2) else 0) * 2) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod']
          simp_rw [ENNReal.tsum_mul_left, P659.ring_mass]
          rw [ENNReal.tsum_mul_right]
      _ ≤ ENNReal.ofReal (C * P / M) * θ * (ENNReal.ofReal (2 / (M * P)) * 2) := by gcongr; exact square_tail (by nlinarith)
      _ = ENNReal.ofReal (C * P / M * (2 / (M * P)) * 2) * θ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]; ring
      _ ≤ _ := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) θ
          rw [show C * P / M * (2 / (M * P)) * 2 = 4 * C / M / M by field_simp; ring]
          exact div_le_self (by positivity) hM
  refine (mul_le_mul' (ENNReal.inv_le_inv.2 (raw_mass hP0 hw)) hsum).trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos he, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; ring

end CriticalFK.P2131
