import CriticalFK.S20StatementsScales
import CriticalFK.P398Units

/-! P398: U10.3.scales (p.180) and E11.1 (p.197), without hypotheses. -/
noncomputable section
open Filter Set Real
open scoped Topology
namespace CriticalFK.P398
open S20

lemma valid_facts {c : ScaleParameters} (hc : c.Valid) :
    0 < c.exponents.delta ∧ 1 < c.exponents.b ∧ c.exponents.b - 1 < c.exponents.delta / 8 ∧
      0 < c.exponents.s ∧ c.exponents.s < c.exponents.sigma ∧ 1 < c.aPlus ∧
      c.bMinus < c.exponents.b ∧ 2 ≤ c.shellRatio := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, h11, h12, h13, h14, h15, h16, h17⟩ := hc
  exact ⟨h6, h8.trans h9, h10.trans_le (min_le_left _ _), by linarith, h4, h8.trans h11, h13, h17⟩

/-- The bounds of `point` for a whole admissible sequence, with constants
which depend only on `delta`. -/
lemma units {c : ScaleParameters} {s : ℕ → LargeParameters} (hs : AdmissibleSequence c s)
    (H : ℝ) : ∀ᶠ n in atTop, ∀ y : ℝ, 0 ≤ y → y ≤ c.exponents.b * (s n).N + H →
      0 < (s n).T ∧
      c.exponents.delta / 2 * log (s n).pStar ≤ log (tangentTime (s n) y) ∧
      log (tangentTime (s n) y) ≤ log (s n).p ∧
      log (s n).p ≤ log (s n).pStar - (s n).k ∧
      c.exponents.delta / 10 * (s n).p * exp (-y) ≤ tangentPerimeter (s n) y ∧
      tangentPerimeter (s n) y ≤ 2 * (s n).p * exp (-y) := by
  obtain ⟨hc, hP, hp, hN, hT⟩ := hs
  obtain ⟨hδ, hb1, hb, -⟩ := valid_facts hc
  have hL : Tendsto (fun n => log (s n).pStar) atTop atTop := Real.tendsto_log_atTop.comp hP
  have hl : Tendsto (fun n => log ((s n).p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hp)
  have hsmall : ∀ᶠ L : ℝ in atTop, log L + 1 + H ≤ 3 / 8 * c.exponents.delta * L := by
    have h1 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.add
      ((tendsto_const_nhds (x := 1 + H)).div_atTop tendsto_id)).eventually
      (gt_mem_nhds (show (0 : ℝ) + 0 < 3 / 8 * c.exponents.delta by linarith))
    filter_upwards [h1, eventually_gt_atTop 0] with L h1 h2
    simp only [id] at h1
    rw [← add_div, div_lt_iff₀ h2] at h1
    linarith
  filter_upwards [hT, hl.eventually_ge_atTop 6, hL.eventually hsmall] with n hT hl hsmall y hy0 hy
  obtain ⟨hP1, hband, -, hr⟩ := hT
  exact point hP1 hband hr hδ hb hl hsmall (budget_bounds hl).1 (budget_bounds hl).2 hy0 hy

/-- `log r_y` is uniformly large. -/
lemma logs_large {c : ScaleParameters} {s : ℕ → LargeParameters} (hs : AdmissibleSequence c s)
    (H M : ℝ) : ∀ᶠ n in atTop, ∀ y ∈ Icc (0 : ℝ) (c.exponents.b * (s n).N + H),
      0 < tangentTime (s n) y ∧ M ≤ log (tangentTime (s n) y) := by
  have hδ := (valid_facts hs.1).1
  have hL : Tendsto (fun n => c.exponents.delta / 2 * log (s n).pStar) atTop atTop :=
    (Real.tendsto_log_atTop.comp hs.2.1).const_mul_atTop (by linarith)
  filter_upwards [units hs H, hL.eventually_ge_atTop M] with n h hM y hy
  obtain ⟨hT, h1, -⟩ := h y hy.1 hy.2
  exact ⟨mul_pos hT (exp_pos _), hM.trans h1⟩

lemma shifts {c : ScaleParameters} {s : ℕ → LargeParameters} (hs : AdmissibleSequence c s)
    (h H : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop,
      ∀ y ∈ Icc (0 : ℝ) (c.exponents.b * (s n).N + H),
        |tangentPerimeter (s n) (y + h) / tangentPerimeter (s n) y - exp (-h)| < ε ∧
        |((π ^ 2 / 2) * tangentPerimeter (s n) y /
          log (tangentPerimeter (s n) y)) / tangentTime (s n) y - 1| < ε := by
  obtain ⟨M₁, -, h1⟩ := shift_close h hε
  obtain ⟨M₂, -, h2⟩ := unit_close hε
  filter_upwards [logs_large hs H (max M₁ M₂)] with n hn y hy
  obtain ⟨hr, hM⟩ := hn y hy
  have he : tangentTime (s n) (y + h) = tangentTime (s n) y * exp (-h) := by
    rw [tangentTime, tangentTime, neg_add, exp_add, mul_assoc]
  refine ⟨?_, h2 _ hr ((le_max_right _ _).trans hM)⟩
  rw [tangentPerimeter, he]
  exact h1 _ hr ((le_max_left _ _).trans hM)

lemma budget {c : ScaleParameters} {s : ℕ → LargeParameters} (hs : AdmissibleSequence c s)
    {B : ℝ → ℝ} (hB : PowerRatioBound B c.exponents.sigma) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y ∈ scaleInterval c (s n),
      |K * B (tangentPerimeter (s n) y) / goodBudget c B (s n)| < ε := by
  obtain ⟨hδ, hb1, hb, hs0, hσ, ha, hbm, -⟩ := valid_facts hs.1
  obtain ⟨hBpos, C, x₀, hC, hx₀, hB⟩ := hB
  set σ := c.exponents.sigma
  set S := c.exponents.s
  have hσ0 : 0 < σ := hs0.trans hσ
  have hP := hs.2.1
  have hN : Tendsto (fun n => ((s n).N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.2.2.1
  have hcoef : 0 < σ * c.aPlus - S := by nlinarith
  have hlim : Tendsto (fun n => |K| * (C * 2 ^ σ) * exp (-((σ * c.aPlus - S) * (s n).N)))
      atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hN.const_mul_atTop hcoef)).const_mul (|K| * (C * 2 ^ σ))
  have hlow : Tendsto (fun n => c.exponents.delta / 2 * log (s n).pStar) atTop atTop :=
    (Real.tendsto_log_atTop.comp hP).const_mul_atTop (by linarith)
  filter_upwards [units hs 0, hlim.eventually (gt_mem_nhds hε), hP.eventually_ge_atTop 1,
    hN.eventually_ge_atTop 1, hs.2.2.2.2, hlow.eventually_ge_atTop (max 5 (log (5 * x₀)))]
    with n hu hsm hP1 hN1 hT hbig y hy
  have hN0 : (0 : ℝ) < (s n).N := by linarith
  have hP0 : 0 < (s n).pStar := by linarith
  have hyN : (s n).N ≤ y := le_trans (by nlinarith) hy.1
  have hy0 : 0 ≤ y := hN0.le.trans hyN
  obtain ⟨hT0, h1, -, -, -, h5⟩ := hu y hy0 (hy.2.trans (by nlinarith))
  have hr : 0 < tangentTime (s n) y := mul_pos hT0 (exp_pos _)
  -- the unit is above the threshold of the ratio bound
  have hP_low : x₀ ≤ tangentPerimeter (s n) y := by
    have hx : 5 ≤ log (tangentTime (s n) y) := (le_max_left _ _).trans (hbig.trans h1)
    have hrx : 5 * x₀ ≤ tangentTime (s n) y :=
      (Real.log_le_log_iff (by linarith) hr).1 ((le_max_right _ _).trans (hbig.trans h1))
    have hc1 : 1 / 5 ≤ 2 / π ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith [pi_sq_bounds.2]
    have h3 : 5 * x₀ * 5 ≤ tangentTime (s n) y * log (tangentTime (s n) y) :=
      mul_le_mul hrx hx (by norm_num) hr.le
    rw [tangentPerimeter, mul_assoc]
    nlinarith [mul_le_mul hc1 h3 (by linarith) (by positivity)]
  have hPy : 0 < tangentPerimeter (s n) y := by linarith
  have hratio : tangentPerimeter (s n) y / (s n).pStar ≤ 2 * exp (-((s n).k + y)) := by
    rw [div_le_iff₀ hP0]
    refine h5.trans ?_
    calc 2 * ((s n).p : ℝ) * exp (-y)
        ≤ 2 * ((s n).pStar * exp (-((s n).k : ℝ))) * exp (-y) := by
          have := hT.2.1.2.2; gcongr
      _ = _ := by rw [neg_add, exp_add]; ring
  have hle : tangentPerimeter (s n) y ≤ (s n).pStar := by
    rw [← div_le_one hP0]
    refine hratio.trans ?_
    have hk : (0 : ℝ) ≤ (s n).k := Nat.cast_nonneg _
    have h6 : 1 + ((s n).k + y) ≤ exp ((s n).k + y) := by
      linarith [Real.add_one_le_exp (((s n).k : ℝ) + y)]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    linarith
  have hb1 := hB _ _ hP_low hle
  have hBy : 0 < B (tangentPerimeter (s n) y) := hBpos _ (hx₀.trans hP_low)
  have hBP : 0 < B (s n).pStar := hBpos _ hP1
  have hpow : (tangentPerimeter (s n) y / (s n).pStar) ^ σ ≤
      2 ^ σ * exp (-(σ * ((s n).k + y))) := by
    refine (Real.rpow_le_rpow (by positivity) hratio hσ0.le).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) (exp_pos _).le, ← Real.exp_mul]
    congr 2; ring
  refine lt_of_le_of_lt ?_ hsm
  have hgb : goodBudget c B (s n) = B (s n).pStar * exp (-(S * ((s n).k + (s n).N))) := by
    rw [goodBudget, neg_mul]
  have habs : |K * B (tangentPerimeter (s n) y) / goodBudget c B (s n)| =
      |K| * (B (tangentPerimeter (s n) y) / B (s n).pStar *
        exp (S * ((s n).k + (s n).N))) := by
    rw [hgb, abs_div, abs_mul, abs_of_pos hBy, abs_of_pos (mul_pos hBP (exp_pos _)),
      Real.exp_neg]
    field_simp
  rw [habs, mul_assoc |K|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg K)
  calc B (tangentPerimeter (s n) y) / B (s n).pStar * exp (S * ((s n).k + (s n).N))
      ≤ C * (2 ^ σ * exp (-(σ * ((s n).k + y)))) * exp (S * ((s n).k + (s n).N)) := by
        gcongr
        exact hb1.trans (mul_le_mul_of_nonneg_left hpow hC.le)
    _ = C * 2 ^ σ * exp (-(σ * ((s n).k + y)) + S * ((s n).k + (s n).N)) := by
        rw [exp_add]; ring
    _ ≤ C * 2 ^ σ * exp (-((σ * c.aPlus - S) * (s n).N)) := by
        have hk : (0 : ℝ) ≤ (s n).k := Nat.cast_nonneg _
        have hya : c.aPlus * (s n).N ≤ y := hy.1
        have h7 := mul_le_mul_of_nonneg_left hya hσ0.le
        have h8 := mul_le_mul_of_nonneg_right hσ.le hk
        gcongr
        linarith

/-- U10.3.scales, p.180. -/
theorem U10_3_scales_of : CriticalFK.S20.U10_3_scales := by
  intro c s hs
  have hδ := (valid_facts hs.1).1
  have hδ4 : c.exponents.delta < 1 / 4 := hs.1.1.2.2.2.2.2.2.1.trans_le (min_le_left _ _)
  refine ⟨fun H => ⟨c.exponents.delta / 2, c.exponents.delta / 10, 2, by linarith, by linarith,
    by norm_num, ?_⟩, fun h H ε hε => shifts hs h H hε, fun B hB K ε hε => budget hs hB K hε⟩
  filter_upwards [units hs H, hs.2.1.eventually_gt_atTop 1] with n hu hP y hy
  obtain ⟨hT, h1, h2, h3, h4, h5⟩ := hu y hy.1 hy.2
  have hL : 0 < log (s n).pStar := Real.log_pos hP
  have hk : (0 : ℝ) ≤ (s n).k := Nat.cast_nonneg _
  have hr : 0 < tangentTime (s n) y := mul_pos hT (exp_pos _)
  refine ⟨?_, by nlinarith, by linarith, h4, h5⟩
  rw [Real.rpow_def_of_pos (by linarith), ← Real.le_log_iff_exp_le hr]
  linarith

/-! ### Integer levels -/

lemma ratio_exp {R : ℕ} (hR : 2 ≤ R) (j : ℕ) : exp (-(j * log R)) = ((R : ℝ) ^ j)⁻¹ := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  rw [exp_neg, mul_comm, exp_mul, exp_log hR0, rpow_natCast]

lemma shell_r {c : ScaleParameters} (hR : 2 ≤ c.shellRatio) (s : LargeParameters) (j : ℕ) :
    (shellScales c s).r j = tangentTime s (j * log c.shellRatio) := by
  rw [tangentTime, ratio_exp hR, S21.Scales.r, div_eq_mul_inv]; rfl

lemma shell_P {c : ScaleParameters} (hR : 2 ≤ c.shellRatio) (s : LargeParameters) (j : ℕ) :
    (shellScales c s).P j = tangentPerimeter s (j * log c.shellRatio) := by
  rw [tangentPerimeter, S21.Scales.P, shell_r hR]

lemma level_mem {c : ScaleParameters} (hR : 2 ≤ c.shellRatio) (hb : 0 < c.exponents.b)
    (s : LargeParameters) (H : ℕ) {j : ℕ} (hj : j ≤ (shellScales c s).J + H) :
    (j * log c.shellRatio : ℝ) ∈
      Icc (0 : ℝ) (c.exponents.b * s.N + H * log c.shellRatio) := by
  have hg : 0 < log (c.shellRatio : ℝ) := Real.log_pos (by exact_mod_cast hR)
  refine ⟨by positivity, ?_⟩
  have h1 : ((shellScales c s).J : ℝ) ≤ c.exponents.b * s.N / log c.shellRatio :=
    Nat.floor_le (div_nonneg (mul_nonneg hb.le (Nat.cast_nonneg s.N)) hg.le)
  rw [le_div_iff₀ hg] at h1
  have h2 : (j : ℝ) ≤ (shellScales c s).J + H := by exact_mod_cast hj
  nlinarith

/-- E11.1, p.197. -/
theorem E11_1_of : CriticalFK.S20.E11_1 := by
  intro c s hs
  obtain ⟨hδ, hb1, -, -, -, -, -, hR⟩ := valid_facts hs.1
  have hb0 : 0 < c.exponents.b := by linarith
  have hR0 : (0 : ℝ) < c.shellRatio := by exact_mod_cast (by omega : 0 < c.shellRatio)
  refine ⟨fun H => ?_, fun h H ε hε => ?_, fun H ε hε => ?_⟩
  · obtain ⟨ε, l, u, hε, hl, hu, h⟩ := (U10_3_scales_of c s hs).1 (H * log c.shellRatio)
    refine ⟨ε, l, u, hε, hl, hu, h.mono fun n hn j hj => ?_⟩
    obtain ⟨h1, h2, h3, -⟩ := hn _ (level_mem hR hb0 (s n) H hj)
    rw [shell_r hR]
    exact ⟨h1, h2, h3⟩
  · filter_upwards [shifts hs (h * log c.shellRatio) (H * log c.shellRatio) hε] with n hn j hj hjh
    have h1 := (hn _ (level_mem hR hb0 (s n) H hj)).1
    have h2 : (((j : ℤ) + h).toNat : ℝ) = j + h := by
      have : ((((j : ℤ) + h).toNat : ℤ) : ℝ) = (((j : ℤ) + h : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg hjh]
      exact_mod_cast this
    have h3 : exp (-(h * log c.shellRatio)) = (c.shellRatio : ℝ) ^ (-h) := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos hR0]
      push_cast; congr 1; ring
    rw [shell_P hR, shell_P hR, h2, add_mul, ← h3]
    exact h1
  · have hM : 0 < 5 / ε := by positivity
    filter_upwards [logs_large hs (H * log c.shellRatio) (max 5 (5 / ε))] with n hn j hj
    obtain ⟨hr, hM'⟩ := hn _ (level_mem hR hb0 (s n) H hj)
    rw [shell_P hR, shell_r hR, tangentPerimeter]
    set r := tangentTime (s n) (j * log c.shellRatio)
    have h5 : 5 ≤ log r := (le_max_left _ _).trans hM'
    have hrM : 5 / ε < r := by
      have := (le_max_right _ _).trans hM'
      linarith [Real.log_le_sub_one_of_pos hr]
    have hε1 : 1 / ε < r := lt_of_le_of_lt (by gcongr; norm_num) hrM
    have hc1 : 1 / 5 ≤ 2 / π ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith [pi_sq_bounds.2]
    have hP : r ≤ 2 / π ^ 2 * r * log r := by
      calc r = 1 / 5 * r * 5 := by ring
        _ ≤ _ := by gcongr
    have hlt : 1 / r < ε := by rwa [one_div_lt hr hε]
    exact ⟨hlt, lt_of_le_of_lt (one_div_le_one_div_of_le hr hP) hlt⟩

end CriticalFK.P398
