import CriticalFK.P435Law

/-! P435, second cut, part 34: **`Q9_first`** from `Q7_R`, `Q8_Z` and `Q8_bound`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open IGBlueprint.Lib.N5_3Fin (Good)
open CriticalFK.S41 (len bank D2 D3 beadBy chainBy chainLen lineTouching diskBy weldInt)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435

/-! ## Windows which cover all lengths -/

/-- A tent on `(1/(n+1), n+1)`. -/
def tent (n : ℕ) (x : ℝ≥0∞) : ℝ≥0∞ := min (((n : ℝ≥0∞) + 1) * x - 1) (min 1 (((n : ℝ≥0∞) + 1) - x))

theorem n1_ne (n : ℕ) : ((n : ℝ≥0∞) + 1) ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩
theorem n1_real (n : ℕ) : ENNReal.ofReal ((n : ℝ) + 1) = (n : ℝ≥0∞) + 1 := by
  rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]

def win (n : ℕ) : Win where
  fn x := (2⁻¹ : ℝ≥0∞) ^ n * tent n x
  cont := (ENNReal.continuous_const_mul (ENNReal.pow_ne_top (by simp))).comp
    (((ENNReal.continuous_sub_right 1).comp (ENNReal.continuous_const_mul (n1_ne n))).min (continuous_const.min (ENNReal.continuous_sub_left (n1_ne n))))
  lo := 1 / ((n : ℝ) + 1)
  hi := (n : ℝ) + 1
  lo_pos := by positivity
  sup := 1
  le x := by
    refine mul_le_one' (pow_le_one' (by simp) n) ?_
    exact (min_le_right _ _).trans (min_le_left _ _)
  out x hx := by
    have h0 : tent n x = 0 := by
      unfold tent
      by_cases h1 : ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ x
      · have h2 : ¬ x ≤ ENNReal.ofReal ((n : ℝ) + 1) := fun h => hx ⟨h1, h⟩
        rw [n1_real] at h2
        rw [tsub_eq_zero_of_le (not_le.1 h2).le, min_eq_right zero_le_one, min_eq_right zero_le]
      · have h3 : ((n : ℝ≥0∞) + 1) * x ≤ 1 := by
          calc _ ≤ ((n : ℝ≥0∞) + 1) * ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by gcongr; exact (not_le.1 h1).le
            _ = 1 := by
              rw [← n1_real, ← ENNReal.ofReal_mul (by positivity), mul_one_div_cancel (by positivity), ENNReal.ofReal_one]
        rw [tsub_eq_zero_of_le h3, min_eq_left zero_le]
    rw [h0, mul_zero]

theorem win_hi (n : ℕ) : 0 < (win n).hi := show (0 : ℝ) < (n : ℝ) + 1 by positivity

theorem win_ev {x : ℝ≥0∞} (h0 : x ≠ 0) (h1 : x ≠ ⊤) : ∀ᶠ n in atTop, (win n).fn x ≠ 0 := by
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.2 h0)
  obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt h1
  filter_upwards [eventually_ge_atTop (max N M)] with n hn
  have a1 : (N : ℝ≥0∞) ≤ n := by exact_mod_cast (le_max_left N M).trans hn
  have a2 : (M : ℝ≥0∞) ≤ n := by exact_mod_cast (le_max_right N M).trans hn
  refine mul_ne_zero (pow_ne_zero _ (by simp)) (ne_of_gt (lt_min (tsub_pos_iff_lt.2 ?_) (lt_min one_pos (tsub_pos_iff_lt.2 ?_))))
  · calc 1 = x⁻¹ * x := (ENNReal.inv_mul_cancel h0 h1).symm
      _ < ((n : ℝ≥0∞) + 1) * x := (ENNReal.mul_lt_mul_iff_left h0 h1).2 (hN.trans_le (a1.trans le_self_add))
  · exact hM.trans_le (a2.trans le_self_add)

/-- The sum of the windows. -/
def Gw (x : C2n) : ℝ≥0∞ := ∑' n, Ew (win n) x

theorem measurable_Gw : Measurable Gw := Measurable.tsum fun n => measurable_Ew (win n)

theorem Gw_ne (x : C2n) : Gw x ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n) (by rw [ENNReal.tsum_geometric]; simp) (ENNReal.tsum_le_tsum fun n => ?_)
  have h : ∀ y, (win n).fn y ≤ 1 := (win n).le
  have h1 : (win n).fn (bb .left (0, one) x.1) ≤ (2⁻¹ : ℝ≥0∞) ^ n := mul_le_of_le_one_right' ((min_le_right _ _).trans (min_le_left _ _))
  exact (mul_le_mul' h1 (mul_le_one' (h _) (h _))).trans_eq (mul_one _)

theorem Gw_pos {x : C2n} (P : Pr x) : Gw x ≠ 0 := by
  obtain ⟨-, h2, h3⟩ := aa_bd one P.lone
  have h4 := (bb_bd (0, one) P.str).2
  obtain ⟨n, n1, n2, n3⟩ := ((win_ev P.l0 P.l1).and ((win_ev h2 h3).and (win_ev P.r0 h4))).exists
  exact fun h => mul_ne_zero n1 (mul_ne_zero n2 n3) (ENNReal.tsum_eq_zero.1 h n)

/-! ## The theorem -/

/-- **`Q9_first`.** -/
theorem Q9_first_of (h7 : CriticalFK.S41.Q7_R) (hZ : CriticalFK.S41.Q8_Z) (h8 : CriticalFK.S41.Q8_bound) : CriticalFK.S41.Q9_first := by
  obtain ⟨c, c0, ct, hc⟩ := readings h7 hZ h8
  obtain ⟨S, mS, hS⟩ := P432.exists_sd
  have std₁ : StandardBorelSpace HField := std_field
  have std₂ : StandardBorelSpace Curve := MoT.S13R3.std_curve
  have std₃ : StandardBorelSpace (RawChain HField) := P284.std_chain
  have prl : IsProbabilityMeasure (lineTouching .right) := prob_line .right
  have ne₁ : Nonempty Curve := (lineTouching .right).nonempty_of_neZero
  have ne₂ : Nonempty HField := ⟨0⟩
  have ne₃ : Nonempty (RawChain HField) := ⟨fun _ => none⟩
  set μ := D3.prod (lineTouching .right) with hμ
  have hSe : ∀ᵐ p ∂μ, S p = S41.Cut.sides 2 p := pr_cut.mono fun p hp => hS p.1 p.2 hp.1
  have q₁ : ∀ᵐ p ∂μ, Pr (S p) := by filter_upwards [pr_cut, hSe] with p a b; rw [b]; exact a.2
  have q₂ : ∀ᵐ q ∂(c • nuW), Pr (pch q) := Measure.ae_smul_measure pr_nuW c
  -- equal readings
  have hT : ∀ (n : ℕ) (Qs Rs : List Jd), ∫⁻ p, Tt (win n) Qs Rs (S p) ∂μ = ∫⁻ q, Tt (win n) Qs Rs (pch q) ∂(c • nuW) := fun n Qs Rs => by
    rw [lintegral_smul_measure, smul_eq_mul, ← weld_eq (measurable_Tt _ _ _)]
    exact (lintegral_congr_ae (hSe.mono fun p hp => congrArg (Tt (win n) Qs Rs) hp)).trans (hc (win n) (win n) (win n) Qs (Rs.map rj))
  have hF : ∀ n, ∫⁻ q, Tt (win n) [] [] (pch q) ∂(c • nuW) ≠ ⊤ := fun n => by
    rw [lintegral_smul_measure, smul_eq_mul, ← weld_eq (measurable_Tt _ _ _)]
    refine ENNReal.mul_ne_top ct ?_
    have e := WW_weld (w₁ := win n) (w := win n) (w' := win n) (Rs := []) []
    refine ne_top_of_le_ne_top ?_ (le_of_eq e.symm)
    obtain ⟨C, hC, h⟩ := WW_le (w₁ := win n) (Ag_le (win n) [])
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC (pb_ne _ _)) (Hf_fin (win n) [])) (h _ (measurable_Hf _ _))
  refine ⟨⟨S, mS, hSe.mono fun p hp => hp.symm⟩, c, pos_iff_ne_zero.2 c0, lt_top_iff_ne_top.2 ct, fun F mF => ?_⟩
  -- the sum over the windows
  let F' : C2n → ℝ≥0∞ := fun x => (Gw x)⁻¹ * F x
  have mF' : Measurable F' := measurable_Gw.inv.mul mF
  have hs : ∀ {x : C2n}, Pr x → F x = ∑' n, Ew (win n) x * F' x := fun {x} P => by
    rw [ENNReal.tsum_mul_right]
    show F x = Gw x * ((Gw x)⁻¹ * F x)
    rw [← mul_assoc, ENNReal.mul_inv_cancel (Gw_pos P) (Gw_ne x), one_mul]
  have m₁ : ∀ n, AEMeasurable (fun p => Ew (win n) (S p) * F' (S p)) μ := fun n => (((measurable_Ew _).mul mF').comp mS).aemeasurable
  have m₂ : ∀ n, AEMeasurable (fun q => Ew (win n) (pch q) * F' (pch q)) (c • nuW) := fun n => (((measurable_Ew _).mul mF').comp measurable_pch).aemeasurable
  calc ∫⁻ p, F (S41.Cut.sides 2 p) ∂μ = ∫⁻ p, ∑' n, Ew (win n) (S p) * F' (S p) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hSe, q₁] with p a b
        rw [← a]; exact hs b
    _ = ∑' n, ∫⁻ p, Ew (win n) (S p) * F' (S p) ∂μ := lintegral_tsum m₁
    _ = ∑' n, ∫⁻ q, Ew (win n) (pch q) * F' (pch q) ∂(c • nuW) := tsum_congr fun n =>
        law_ext (win_hi n) mS measurable_pch q₁ q₂ (hT n) (hF n) mF'
    _ = ∫⁻ q, ∑' n, Ew (win n) (pch q) * F' (pch q) ∂(c • nuW) := (lintegral_tsum m₂).symm
    _ = ∫⁻ q, F (pch q) ∂(c • nuW) := lintegral_congr_ae (q₂.mono fun q hq => (hs hq).symm)
    _ = _ := by rw [lintegral_smul_measure, smul_eq_mul, ← weld_eq mF]; rfl

end CriticalFK.P435
