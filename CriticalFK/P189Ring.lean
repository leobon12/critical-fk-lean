import CriticalFK.S09StatementsReservoir
import CriticalFK.S03StatementsRings
import CriticalFK.S03StatementsLeading
import CriticalFK.P82Window

/-! P189, page 83: the base weight of a ring, uniformly in a window of perimeters. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology Classical
namespace CriticalFK.P189
open S03 P82

/-- `B n` times the base weight, without the ring kernel. -/
def rho (n k l : ℕ) : ℝ := B n * (4 / (k + l : ℕ) * f k * f l / normalizedZ n)

lemma base_eq (n k l : ℕ) : B n * S09.basePairWeight n k l = ringKernel k l * rho n k l := by
  unfold S09.basePairWeight rho; ring

lemma ringKernel_nonneg (k l : ℕ) : 0 ≤ ringKernel k l := by unfold ringKernel; positivity

lemma off_nonneg (k l : ℕ) : 0 ≤ if ¬centralWindow k l then ringKernel k l else 0 := by
  by_cases h : centralWindow k l
  · simp [h]
  · simp only [h, not_false_eq_true, ite_true]; exact ringKernel_nonneg k l

lemma off_le (k l : ℕ) : (if ¬centralWindow k l then ringKernel k l else 0) ≤ ringKernel k l := by
  by_cases h : centralWindow k l
  · simp only [h, not_true_eq_false, ite_false]; exact ringKernel_nonneg k l
  · simp [h]

/-- `n → ∞`, `k` in the window, `l` central. -/
def W3 (a b : ℝ) : Filter (ℕ × ℕ × ℕ) :=
  comap Prod.fst atTop ⊓ 𝓟 {p | scaleWindow a b p.1 p.2.1 ∧ centralWindow p.2.1 p.2.2}

lemma eventually_W3 {a b : ℝ} {P : ℕ × ℕ × ℕ → Prop} :
    (∀ᶠ p in W3 a b, P p) ↔ ∃ N : ℕ, ∀ n k l : ℕ, N ≤ n → scaleWindow a b n k → centralWindow k l →
      P (n, k, l) := by
  unfold W3
  rw [eventually_inf_principal, eventually_comap, eventually_atTop]
  constructor
  · rintro ⟨N, h⟩
    exact ⟨N, fun n k l hn hk hl => h n hn (n, k, l) rfl ⟨hk, hl⟩⟩
  · rintro ⟨N, h⟩
    exact ⟨N, fun n hn p hp hk => by subst hp; exact h p.1 p.2.1 p.2.2 hn hk.1 hk.2⟩

lemma W3_fst (a b : ℝ) : Tendsto (fun p : ℕ × ℕ × ℕ => (p.1, p.2.1)) (W3 a b) (W a b) := by
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 (tendsto_comap.mono_left inf_le_left), tendsto_principal.2 ?_⟩
  exact mem_inf_of_right (fun p hp => hp.1)

lemma W3_ratio (h : U3_ringConcentration) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun p : ℕ × ℕ × ℕ => (p.2.2 : ℝ) / p.2.1) (W3 a b) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := h.2.2.2.2 a b (ε / 2) ha hab (half_pos hε)
  refine eventually_W3.2 ⟨N, fun n k l hn hk hl => ?_⟩
  rw [Real.dist_eq]
  exact (hN n k l hn hk hl).trans_lt (half_lt_self hε)

lemma W3_snd (h : U3_ringConcentration) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun p : ℕ × ℕ × ℕ => (p.1, p.2.2)) (W3 a b) (W (a / 2) (2 * b)) := by
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 (tendsto_comap.mono_left inf_le_left), tendsto_principal.2 ?_⟩
  filter_upwards [(W3_ratio h ha hab).eventually (Icc_mem_nhds (a := 1/2) (b := 2) (by norm_num) (by norm_num)),
    (W3_fst a b).eventually (pos_W ha)] with p hp ⟨_, hB, h3, h4, h5⟩
  have e1 := (le_div_iff₀ h5).1 hp.1
  have e2 := (div_le_iff₀ h5).1 hp.2
  exact ⟨(le_div_iff₀ hB).2 (by nlinarith), (div_le_iff₀ hB).2 (by nlinarith)⟩

/-- The partition function in its own scale. -/
lemma Z_ratio (h : E3_1a) : Tendsto (fun n : ℕ => normalizedZ n * (n : ℝ) ^ 2 * log n ^ 2) atTop (𝓝 (8 * π ^ 2)) := by
  have := h.mul_const (8 * π ^ 2)
  rw [one_mul] at this
  refine this.congr fun n => ?_
  have : (8 * π ^ 2) ≠ 0 := by positivity
  field_simp

/-- The weight for central `l`, uniformly. -/
lemma rho_tendsto (hd : U3_criticalDisk) (hr : U3_ringConcentration) (hz : E3_1a) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun p : ℕ × ℕ × ℕ => rho p.1 p.2.1 p.2.2 * (p.2.1 / B p.1) ^ 5) (W3 a b)
      (𝓝 (1 / (4 * π ^ 2))) := by
  have h1 := (rf_tendsto hd ha hab).comp (W3_fst a b)
  have h2 := (rf_tendsto hd (half_pos ha) (show a / 2 < 2 * b by linarith)).comp (W3_snd hr ha hab)
  have h3 := (Z_ratio hz).comp ((fst_W a b).comp (W3_fst a b))
  have h4 := W3_ratio hr ha hab
  have h5 := (((h1.mul h2).const_mul 4).div h3 (by positivity)).mul
    ((((h4.const_add 1).mul (h4.pow 2)).inv₀ (by norm_num)))
  have e : 4 * ((1 : ℝ) * 1) / (8 * π ^ 2) * ((1 + 1) * 1 ^ 2)⁻¹ = 1 / (4 * π ^ 2) := by
    field_simp; norm_num
  rw [e] at h5
  refine h5.congr' ?_
  filter_upwards [(W3_fst a b).eventually (pos_W ha), (W3_snd hr ha hab).eventually (pos_W (half_pos ha))]
    with p ⟨hp, hB, h3, h4, h5⟩ ⟨_, _, _, _, h6⟩
  have hn1 : (1:ℝ) < p.1 := by exact_mod_cast (show 1 < p.1 by omega)
  have hl := log_pos hn1
  change 4 * (rf (p.1, p.2.1) * rf (p.1, p.2.2)) / (normalizedZ p.1 * (p.1 : ℝ) ^ 2 * log p.1 ^ 2) *
    ((1 + (p.2.2 : ℝ) / p.2.1) * ((p.2.2 : ℝ) / p.2.1) ^ 2)⁻¹ = _
  dsimp only [rf, rho]
  have hs : (0:ℝ) < p.2.1 + p.2.2 := by positivity
  by_cases hZ : normalizedZ p.1 = 0
  · simp [hZ]
  push_cast
  field_simp

/-- A crude bound for all `l`. -/
lemma rho_crude (hd : U3_criticalDisk) (hz : E3_1a) : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n k l : ℕ, N ≤ n → 0 < k →
    0 ≤ rho n k l ∧ rho n k l ≤ C * B n ^ 5 := by
  obtain ⟨F, hF⟩ := hd.2.2.2
  have hF0 : 0 < F := (hd.1 0).2.2.trans_le (hF 0)
  have h1 := (Z_ratio hz).eventually (lt_mem_nhds (show 4 * π ^ 2 < 8 * π ^ 2 by nlinarith [pi_pos, sq_nonneg π]))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and (log_nat.eventually (eventually_ge_atTop (1:ℝ))))
  refine ⟨F ^ 2 * π ^ 2 , by positivity, max N 2, le_max_right _ _, fun n k l hn hk => ?_⟩
  obtain ⟨g1, g2⟩ := hN n ((le_max_left _ _).trans hn)
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hB := (P70.units_positive n hn2).1
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 < log (n:ℝ) := by linarith
  have hZ : 0 < normalizedZ n := by
    have : 0 < normalizedZ n * ((n : ℝ) ^ 2 * log n ^ 2) := by rw [← mul_assoc]; exact (by positivity : 0 < 4 * π ^ 2).trans g1
    exact pos_of_mul_pos_left this (by positivity)
  have hfk := (hd.1 k).2.2
  have hfl := (hd.1 l).2.2
  have hk1 : (1:ℝ) ≤ (k + l : ℕ) := by exact_mod_cast (show 1 ≤ k + l by omega)
  refine ⟨by unfold rho; positivity, ?_⟩
  -- `1/Z ≤ B⁴ π²/4`
  have hZi : 1 / normalizedZ n ≤ B n ^ 4 * π ^ 2 / 4 := by
    rw [div_le_iff₀ hZ]
    have e : B n ^ 4 = 16 / π ^ 4 * (n:ℝ) ^ 2 * log n ^ 4 := by
      rw [show B n ^ 4 = (B n ^ 2) ^ 2 by ring, B_sq]; ring
    rw [e]
    have hl2 : 1 ≤ log (n:ℝ) ^ 2 := one_le_pow₀ g2
    have : 4 * π ^ 2 * 1 ≤ normalizedZ n * (n:ℝ) ^ 2 * log n ^ 2 * log n ^ 2 := by
      gcongr
    have hpi : 0 < π ^ 2 := by positivity
    have e2 : 16 / π ^ 4 * (n:ℝ) ^ 2 * log n ^ 4 * π ^ 2 / 4 * normalizedZ n =
        4 / π ^ 2 * (normalizedZ n * (n:ℝ) ^ 2 * log n ^ 2 * log n ^ 2) := by field_simp; ring
    rw [e2]
    calc (1:ℝ) ≤ 4 / π ^ 2 * (4 * π ^ 2 * 1) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have h4 : 4 / ((k + l : ℕ) : ℝ) ≤ 4 := div_le_self (by norm_num) hk1
  unfold rho
  calc B n * (4 / (k + l : ℕ) * f k * f l / normalizedZ n)
      = B n * (4 / (k + l : ℕ) * f k * f l * (1 / normalizedZ n)) := by ring
    _ ≤ B n * (4 * F * F * (B n ^ 4 * π ^ 2 / 4)) := by
        gcongr
        · exact hF k
        · exact hF l
    _ = F ^ 2 * π ^ 2 * B n ^ 5 := by ring

/-- The ring kernel off the central window, against any power of the scale. -/
lemma tail_tendsto (hr : U3_ringConcentration) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun p : ℕ × ℕ => B p.1 ^ 5 * ∑' l : ℕ, if ¬centralWindow p.2 l then ringKernel p.2 l else 0)
      (W a b) (𝓝 0) := by
  obtain ⟨c, C, K, hc, hC, hK⟩ := hr.2.2.1
  have h1 : Tendsto (fun x : ℝ => C * (x ^ 10 / √a ^ 10 * exp (-c * x))) atTop (𝓝 0) := by
    have := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 10).comp (tendsto_id.const_mul_atTop hc)
    have := this.const_mul (C / √a ^ 10 / c ^ 10)
    rw [mul_zero] at this
    refine this.congr fun x => ?_
    simp only [Function.comp_apply, id]
    rw [neg_mul]
    field_simp
  have h2 : Tendsto (fun p : ℕ × ℕ => √(a * B p.1)) (W a b) atTop :=
    tendsto_sqrt_atTop.comp ((P70.B_tendsto.const_mul_atTop ha).comp (fst_W a b))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h1.comp h2) ?_ ?_
  · filter_upwards [pos_W ha] with p ⟨_, hB, _, _, _⟩
    exact mul_nonneg (by positivity) (tsum_nonneg fun l => off_nonneg _ l)
  · filter_upwards [pos_W ha, (snd_W (b := b) ha).eventually (eventually_ge_atTop K)] with p ⟨_, hB, h3, _, _⟩ hk
    have h4 : (∑' l : ℕ, if ¬centralWindow p.2 l then ringKernel p.2 l else 0) ≤ C * exp (-c * √p.2) := by
      have h5 := hK p.2 hk
      have hs : Summable (fun l => if ¬centralWindow p.2 l then ringKernel p.2 l else 0) := by
        refine Summable.of_nonneg_of_le (fun l => off_nonneg _ l)
          (fun l => off_le _ l) (hr.1 p.2).summable
      have e : (∑' l : ℕ, if ¬centralWindow p.2 l then ENNReal.ofReal (ringKernel p.2 l) else 0) =
          ENNReal.ofReal (∑' l : ℕ, if ¬centralWindow p.2 l then ringKernel p.2 l else 0) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun l => off_nonneg _ l) hs]
        refine tsum_congr fun l => ?_
        split_ifs <;> simp
      rw [e] at h5
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h5
    simp only [Function.comp_apply]
    have hq : √(a * B p.1) ≤ √p.2 := sqrt_le_sqrt h3
    have e5 : √(a * B p.1) ^ 10 / √a ^ 10 = B p.1 ^ 5 := by
      rw [sqrt_mul ha.le, mul_pow, mul_div_cancel_left₀ _ (by positivity),
        show √(B p.1) ^ 10 = (√(B p.1) ^ 2) ^ 5 by ring, sq_sqrt hB.le]
    rw [e5]
    calc B p.1 ^ 5 * _ ≤ B p.1 ^ 5 * (C * exp (-c * √p.2)) := by gcongr
      _ ≤ B p.1 ^ 5 * (C * exp (-c * √(a * B p.1))) := by
          have : -c * √p.2 ≤ -c * √(a * B p.1) := by nlinarith
          gcongr
      _ = _ := by ring

end CriticalFK.P189
