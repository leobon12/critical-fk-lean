import CriticalFK.S20DefsScales

/-! The uniform logarithmic scale interval has a diverging number of sites. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P511

lemma logLevels_card_lower (c : S20.ScaleParameters) (s : S20.LargeParameters) :
    (c.bMinus - c.aPlus) / Real.log c.shellRatio * s.N - 1 ≤
      ((S20.logLevels c s).card : ℝ) := by
  have hf := Int.lt_floor_add_one (c.bMinus * s.N / Real.log c.shellRatio)
  have hc := Int.ceil_lt_add_one (c.aPlus * s.N / Real.log c.shellRatio)
  have hn : (⌊c.bMinus * s.N / Real.log c.shellRatio⌋ + 1 -
      ⌈c.aPlus * s.N / Real.log c.shellRatio⌉ : ℤ) ≤
      ((⌊c.bMinus * s.N / Real.log c.shellRatio⌋ + 1 -
        ⌈c.aPlus * s.N / Real.log c.shellRatio⌉).toNat : ℤ) := by omega
  have hn' : ((⌊c.bMinus * s.N / Real.log c.shellRatio⌋ : ℤ) : ℝ) + 1 -
      ((⌈c.aPlus * s.N / Real.log c.shellRatio⌉ : ℤ) : ℝ) ≤
      ((S20.logLevels c s).card : ℝ) := by
    unfold S20.logLevels
    rw [Int.card_Icc]
    exact_mod_cast hn
  calc
    (c.bMinus - c.aPlus) / Real.log c.shellRatio * s.N - 1 =
      c.bMinus * s.N / Real.log c.shellRatio -
        c.aPlus * s.N / Real.log c.shellRatio - 1 := by ring
    _ ≤ _ := by linarith

lemma logLevels_card_tendsto {c : S20.ScaleParameters} {s : ℕ → S20.LargeParameters}
    (hs : S20.AdmissibleSequence c s) :
    Tendsto (fun n => ((S20.logLevels c (s n)).card : ℝ)) atTop atTop := by
  have hR : (1 : ℝ) < c.shellRatio := by
    exact_mod_cast (show 1 < c.shellRatio from lt_of_lt_of_le (by decide) hs.1.2.2.2.2.2.2.2)
  have hcoeff : 0 < (c.bMinus - c.aPlus) / Real.log c.shellRatio :=
    div_pos (sub_pos.mpr hs.1.2.2.1) (Real.log_pos hR)
  have hN : Tendsto (fun n => ((s n).N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.2.2.1
  apply tendsto_atTop_mono (fun n => logLevels_card_lower c (s n))
  simpa only [sub_eq_add_neg] using
    tendsto_atTop_add_const_right atTop (-1 : ℝ) (hN.const_mul_atTop hcoeff)

lemma logLevels_eventually_nonempty {c : S20.ScaleParameters} {s : ℕ → S20.LargeParameters}
    (hs : S20.AdmissibleSequence c s) :
    ∀ᶠ n in atTop, (S20.logLevels c (s n)).Nonempty := by
  filter_upwards [(logLevels_card_tendsto hs).eventually_gt_atTop 0] with n hn
  exact Finset.card_pos.mp (by exact_mod_cast hn)

lemma logLevels_card_inv_tendsto {c : S20.ScaleParameters} {s : ℕ → S20.LargeParameters}
    (hs : S20.AdmissibleSequence c s) :
    Tendsto (fun n => (((S20.logLevels c (s n)).card : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (logLevels_card_tendsto hs)

end CriticalFK.P511
