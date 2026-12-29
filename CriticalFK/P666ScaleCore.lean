import CriticalFK.S21StatementsScales
import CriticalFK.P398Units

noncomputable section
open Filter Set Real
open scoped Topology
namespace CriticalFK.P666
open S21

lemma g_pos {s : Scales} (hR : 2 ≤ s.R) : 0 < s.g :=
  Real.log_pos (by exact_mod_cast hR)

lemma r_exp (s : Scales) (hR : 2 ≤ s.R) (j : ℕ) :
    s.r j = s.T * exp (-(j * s.g)) := by
  have hR0 : (0 : ℝ) < s.R := by exact_mod_cast (by omega : 0 < s.R)
  rw [Scales.r, Scales.g, exp_neg, mul_comm (j : ℝ) (log s.R), exp_mul, exp_log hR0,
    rpow_natCast, div_eq_mul_inv]

lemma log_r (s : Scales) (hT : 0 < s.T) (hR : 2 ≤ s.R) (j : ℕ) :
    log (s.r j) = log s.T - j * s.g := by
  rw [r_exp s hR, log_mul hT.ne' (exp_pos _).ne', log_exp]; ring

lemma level_bound {s : Scales} (hR : 2 ≤ s.R) (hbN : 0 ≤ s.b * s.N)
    {j H : ℕ} (hj : j ≤ s.J + H) : (j : ℝ) * s.g ≤ s.b * s.N + H * s.g := by
  have hg := g_pos hR
  have h1 : (s.J : ℝ) ≤ s.b * s.N / s.g := Nat.floor_le (div_nonneg hbN hg.le)
  rw [le_div_iff₀ hg] at h1
  have h2 : (j : ℝ) ≤ s.J + H := by exact_mod_cast hj
  nlinarith

lemma exponent_facts {a : ScaleSequence} (ha : a.Admissible) :
    0 < a.exponent.delta ∧ 1 < a.exponent.b ∧ a.exponent.b - 1 < a.exponent.delta / 8 := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, -⟩ := ha
  exact ⟨h6, h8.trans h9, h10.trans_le (min_le_left _ _)⟩

/-- The normalization limit supplies the only bounds on the external time unit needed below. -/
lemma time_bounds {a : ScaleSequence} (ha : a.Admissible) :
    ∀ᶠ n in atTop, (a.p n : ℝ) / log (a.p n) ≤ a.T n ∧
      a.T n ≤ 6 * ((a.p n : ℝ) / log (a.p n)) := by
  have hlim := ha.2.2.2.2.2.2
  have hlow : (1 : ℝ) < π ^ 2 / 2 := by linarith [P398.pi_sq_bounds.1]
  have hhigh : π ^ 2 / 2 < (6 : ℝ) := by linarith [P398.pi_sq_bounds.2]
  filter_upwards [hlim.eventually (lt_mem_nhds hlow), hlim.eventually (gt_mem_nhds hhigh),
    ha.2.2.2.1.eventually_gt_atTop 1] with n hn1 hn2 hp
  have hp' : (1 : ℝ) < a.p n := by exact_mod_cast hp
  have hq : 0 < (a.p n : ℝ) / log (a.p n) := div_pos (by linarith) (log_pos hp')
  exact ⟨by simpa using (lt_div_iff₀ hq).1 hn1 |>.le, (div_lt_iff₀ hq).1 hn2 |>.le⟩

/-- Uniform logarithmic bounds, with constants independent of the finite extension. -/
lemma sequence_logs {a : ScaleSequence} (ha : a.Admissible) {R : ℕ} (hR : 2 ≤ R)
    (H : ℕ) : ∀ᶠ n in atTop, ∀ j ≤ (a.scale R n).J + H,
      0 < (a.scale R n).r j ∧
      a.exponent.delta / 2 * log (a.pStar n) ≤ log ((a.scale R n).r j) ∧
      log ((a.scale R n).r j) ≤ log (a.pStar n) := by
  obtain ⟨hδ, hb, hbδ⟩ := exponent_facts ha
  have hL := Real.tendsto_log_atTop.comp ha.2.2.1
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ha.2.2.2.1)
  have hsmall : ∀ᶠ x : ℝ in atTop,
      log x + 1 + H * log R ≤ 3 / 8 * a.exponent.delta * x := by
    have ht := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.add
      ((tendsto_const_nhds (x := 1 + H * log R)).div_atTop tendsto_id)).eventually
        (gt_mem_nhds (show (0 : ℝ) + 0 < 3 / 8 * a.exponent.delta by linarith))
    filter_upwards [ht, eventually_gt_atTop 0] with x hx hx0
    simp only [id] at hx
    rw [← add_div, div_lt_iff₀ hx0] at hx
    linarith
  filter_upwards [time_bounds ha, hl.eventually_ge_atTop 6, hL.eventually hsmall,
    ha.2.2.2.2.2.1] with n hT hl hsmall hrange j hj
  have hy0 : 0 ≤ (j : ℝ) * log R := mul_nonneg (Nat.cast_nonneg _)
    (Real.log_pos (by exact_mod_cast hR)).le
  have hy : (j : ℝ) * log R ≤ a.exponent.b * a.N n + H * log R :=
    level_bound (s := a.scale R n) hR
      (mul_nonneg (show 0 ≤ a.exponent.b by linarith) (Nat.cast_nonneg _)) hj
  obtain ⟨hT0, h1, h2, h3, -⟩ := P398.point hrange.1 hrange.2.1 hrange.2.2.2
    hδ hbδ hl hsmall hT.1 hT.2 hy0 hy
  rw [r_exp _ hR]
  exact ⟨mul_pos hT0 (exp_pos _), h1,
    h2.trans (h3.trans (sub_le_self _ (Nat.cast_nonneg _)))⟩

lemma sequence_logs_large {a : ScaleSequence} (ha : a.Admissible) {R : ℕ} (hR : 2 ≤ R)
    (H : ℕ) (M : ℝ) : ∀ᶠ n in atTop, ∀ j ≤ (a.scale R n).J + H,
      0 < (a.scale R n).r j ∧ M ≤ log ((a.scale R n).r j) := by
  have ht := (Real.tendsto_log_atTop.comp ha.2.2.1).const_mul_atTop
    (show 0 < a.exponent.delta / 2 by linarith [(exponent_facts ha).1])
  filter_upwards [sequence_logs ha hR H, ht.eventually_ge_atTop M] with n hn hM j hj
  exact ⟨(hn j hj).1, hM.trans (hn j hj).2.1⟩

lemma shift_exp {R : ℕ} (hR : 2 ≤ R) (h : ℤ) :
    exp (-((h : ℝ) * log R)) = (R : ℝ) ^ (-h) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos hR0]
  push_cast; congr 1; ring

lemma r_signed (s : Scales) (hR : 2 ≤ s.R) (j : ℕ) (h : ℤ)
    (hjh : 0 ≤ (j : ℤ) + h) :
    s.r ((j : ℤ) + h).toNat = s.r j * exp (-((h : ℝ) * s.g)) := by
  have hc : (((j : ℤ) + h).toNat : ℝ) = j + h := by
    exact_mod_cast Int.toNat_of_nonneg hjh
  rw [r_exp _ hR, r_exp _ hR, hc, add_mul, neg_add, exp_add, mul_assoc]

lemma inverse_units {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε)
    (hx : max 5 (5 / ε) ≤ log r) :
    1 / r < ε ∧ 1 / (2 / π ^ 2 * r * log r) < ε := by
  have h5 : 5 ≤ log r := (le_max_left _ _).trans hx
  have hrM : 5 / ε < r := by
    have := (le_max_right _ _).trans hx
    linarith [Real.log_le_sub_one_of_pos hr]
  have hε1 : 1 / ε < r := lt_of_le_of_lt (by gcongr; norm_num) hrM
  have hc : 1 / 5 ≤ 2 / π ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith [P398.pi_sq_bounds.2]
  have hP : r ≤ 2 / π ^ 2 * r * log r := by
    calc r = 1 / 5 * r * 5 := by ring
      _ ≤ _ := by gcongr
  have hlt : 1 / r < ε := by rwa [one_div_lt hr hε]
  exact ⟨hlt, lt_of_le_of_lt (one_div_le_one_div_of_le hr hP) hlt⟩

end CriticalFK.P666
