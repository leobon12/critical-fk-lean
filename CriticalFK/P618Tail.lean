import CriticalFK.P618Count
import CriticalFK.P618Loop
import CriticalFK.P38ConformalRadius

/-! P618: the span of a loop has an exponential moment, and there is a next loop at a positive distance. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Classical

namespace CriticalFK.P618
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior mapCollection)
open S08 (ChainShape chainCampbell surroundsZero logRadius loopSpan nextDrop)

/-! ### The span -/

theorem bot_ge {L : Loop} (hL : Nice L) : logRadius L - Real.log 4 ≤ P170.botLog L := by
  have hT : P170.Tame L := ⟨hL.zero, hL.pole⟩
  obtain ⟨z, hz, hzb⟩ : P170.botLog L ∈ (fun z : ℂ => Real.log ‖z‖) '' {z | (OnePoint.some z : ST3.Sphere) ∈ L.trace} :=
    (P170.tame_compact hT).1.sInf_mem (P170.tame_compact hT).2
  rw [← hzb]
  have hJ := P39.planeTrace_jordan hL.simple hL.pole
  have h0 : (0 : ℂ) ∈ InteractingSLE.WangWu.jordanIn (P39.planeTrace L) := by
    have h1 : OnePoint.some (0 : ℂ) ∈ loopInterior L := hL.zero
    rw [← P39.inside_eq_loopInterior hL.simple hL.pole] at h1
    exact OnePoint.coe_injective.mem_set_image.mp h1
  have hq := P38.ball_conformalRadius_quarter (P39.jordan_disky hJ h0)
  have hcr : S08.conformalRadius L = P38.conformalRadius (P39.complementWindow L) 0 := P39.s08_conformalRadius_eq hL.simple hL.pole hL.zero
  have hle : S08.conformalRadius L / 4 ≤ ‖z‖ := by
    by_contra hlt
    have h2 := MoT.S05M2.cpt_sub _ _ (hq (mem_ball_zero_iff.2 (by rw [← hcr]; exact not_le.1 hlt)))
    exact h2 hz
  have hc := hL.cr_pos
  calc logRadius L - Real.log 4 = Real.log (S08.conformalRadius L / 4) := (Real.log_div hc.ne' (by norm_num)).symm
    _ ≤ _ := Real.log_le_log (by positivity) hle

/-- The exponent for the span. -/
def sb : ℝ := bb / 2
theorem sb_pos : 0 < sb := half_pos bb_pos

/-- Pointwise bound. -/
theorem span_bound {L : Loop} (hL : Nice L) (h1 : logRadius L ∈ Ico (0 : ℝ) 1) : ENNReal.ofReal (Real.exp (sb * loopSpan L)) ≤
    ENNReal.ofReal (Real.exp bb) * (4 * lw L + ∑' n : ℕ, ENNReal.ofReal (Real.exp (sb * (n + 1))) * out (Real.exp n) lw L) := by
  have hT : P170.Tame L := ⟨hL.zero, hL.pole⟩
  have hw : 1 ≤ ENNReal.ofReal (Real.exp bb) * lw L := by
    rw [lw, wt, if_pos h1.1, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
    have := mul_le_mul_of_nonneg_left h1.2.le bb_pos.le
    linarith
  have h4 : ENNReal.ofReal 4 ≤ ENNReal.ofReal (Real.exp bb) * (4 * lw L) := by
    calc ENNReal.ofReal 4 = 4 * 1 := by simp
      _ ≤ 4 * (ENNReal.ofReal (Real.exp bb) * lw L) := mul_le_mul_right hw _
      _ = _ := by ring
  rw [mul_add]
  have hsb1 : sb ≤ 1 := by unfold sb bb; norm_num
  rw [P170.tame_span hT]
  rcases le_total (P170.topLog L - logRadius L) (logRadius L - P170.botLog L) with hc | hc
  · rw [max_eq_right hc]
    refine le_trans ?_ (h4.trans le_self_add)
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := bot_ge hL
    have h3 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    calc Real.exp (sb * (logRadius L - P170.botLog L)) ≤ Real.exp (sb * Real.log 4) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) sb_pos.le)
      _ ≤ Real.exp (1 * Real.log 4) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hsb1 h3)
      _ = 4 := by rw [one_mul, Real.exp_log (by norm_num)]
  · rw [max_eq_left hc]
    rcases lt_or_ge (P170.topLog L) 0 with ht | ht
    · refine le_trans ?_ (h4.trans le_self_add)
      refine ENNReal.ofReal_le_ofReal ?_
      have : Real.exp (sb * (P170.topLog L - logRadius L)) ≤ 1 := Real.exp_le_one_iff.2
        (mul_nonpos_of_nonneg_of_nonpos sb_pos.le (by linarith [h1.1]))
      linarith
    · refine le_trans ?_ le_add_self
      set n := ⌊P170.topLog L⌋₊ with hn
      have hn1 : (n : ℝ) ≤ P170.topLog L := Nat.floor_le ht
      have hn2 : P170.topLog L < n + 1 := Nat.lt_floor_add_one _
      have hout : L ∈ {L : Loop | L.trace ⊆ S43.disk (Real.exp n)}ᶜ := by
        obtain ⟨x, hx, hx'⟩ := (P170.le_topLog hT n).1 hn1
        exact fun hs => hx' (hs hx)
      calc ENNReal.ofReal (Real.exp (sb * (P170.topLog L - logRadius L)))
          ≤ ENNReal.ofReal (Real.exp (sb * (n + 1))) * (ENNReal.ofReal (Real.exp bb) * lw L) := by
            refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ sb_pos.le))) (le_mul_of_one_le_right bot_le hw)
            linarith [h1.1]
        _ = ENNReal.ofReal (Real.exp bb) * (ENNReal.ofReal (Real.exp (sb * (n + 1))) * out (Real.exp n) lw L) := by
            rw [out, indicator_of_mem hout]; ring
        _ ≤ _ := mul_le_mul_right (ENNReal.le_tsum (f := fun n : ℕ => ENNReal.ofReal (Real.exp (sb * (n + 1))) * out (Real.exp n) lw L) n) _

theorem Sm_tsum (g : ℕ → Loop → ℝ≥0∞) (Γ : LoopCollection) : Sm (fun L => ∑' n, g n L) Γ = ∑' n, Sm (g n) Γ := by
  unfold Sm
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun i => ?_
  by_cases hi : occurrenceLoop i ∈ {L : Loop | surroundsZero L}
  · simp only [indicator_of_mem hi]
  · simp only [indicator_of_notMem hi, tsum_zero]

/-- The geometric series. -/
theorem geo_sum : ∑' n : ℕ, ENNReal.ofReal (Real.exp (sb * (n + 1))) * ENNReal.ofReal ((Real.exp n / 2) ^ (-bb)) ≠ ⊤ := by
  have e : ∀ n : ℕ, ENNReal.ofReal (Real.exp (sb * (n + 1))) * ENNReal.ofReal ((Real.exp n / 2) ^ (-bb)) =
      ENNReal.ofReal ((Real.exp sb * (2 : ℝ) ^ bb) * Real.exp (-sb) ^ n) := fun n => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [Real.div_rpow (Real.exp_pos _).le two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul, ← Real.exp_mul, ← Real.exp_nat_mul]
    have : Real.exp (sb * (n + 1)) * (Real.exp (n * -bb) * 2 ^ bb) = 2 ^ bb * (Real.exp (sb * (n + 1)) * Real.exp (n * -bb)) := by ring
    rw [this, ← Real.exp_add]
    have : Real.exp sb * 2 ^ bb * Real.exp (n * -sb) = 2 ^ bb * (Real.exp sb * Real.exp (n * -sb)) := by ring
    rw [this, ← Real.exp_add]
    congr 2; unfold sb; ring
  simp only [e]
  have hs : Summable fun n : ℕ => (Real.exp sb * (2 : ℝ) ^ bb) * Real.exp (-sb) ^ n :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith [sb_pos]))).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
  exact ENNReal.ofReal_ne_top

variable (h : S43.U6_1a) (hW : S43.WholePlane) (hM : S43.WholePlaneMobius) (hN : S49.LoopNames) (hE : S49.E1_loops)

include h hW hM hN hE in
theorem span_moment : ∫⁻ x in strip, ENNReal.ofReal (Real.exp (sb * x.2.2.1)) ∂chainCampbell S49.whole ≠ ⊤ := by
  obtain ⟨C, hC, hb, ht⟩ := plane_bounds h hW hM hN hE
  set G : ℝ × ℝ → ℝ≥0∞ := (Prod.fst ⁻¹' Ico (0 : ℝ) 1).indicator fun p => ENNReal.ofReal (Real.exp (sb * p.2)) with hG
  have hGm : Measurable G := Measurable.indicator (by fun_prop) (measurable_fst measurableSet_Ico)
  have e : ∫⁻ x in strip, ENNReal.ofReal (Real.exp (sb * x.2.2.1)) ∂chainCampbell S49.whole = ∫⁻ x, G (x.1, x.2.2.1) ∂chainCampbell S49.whole := by
    rw [← lintegral_indicator measurableSet_strip]; rfl
  rw [e, campbell_Sm _ hGm]
  set A : ℝ≥0∞ := ENNReal.ofReal (Real.exp bb) with hA
  set F : Loop → ℝ≥0∞ := fun L => 4 * lw L + ∑' n : ℕ, ENNReal.ofReal (Real.exp (sb * (n + 1))) * out (Real.exp n) lw L with hF
  have hle : ∀ᵐ Γ ∂S49.whole, Sm (fun L => G (logRadius L, loopSpan L)) Γ ≤ A * Sm F Γ := by
    filter_upwards [all_nice hW hM hN] with Γ hΓ
    rw [← Sm_smul]
    refine ENNReal.tsum_le_tsum fun i => ?_
    by_cases hi : occurrenceLoop i ∈ {L : Loop | surroundsZero L}
    · rw [indicator_of_mem hi, indicator_of_mem hi]
      by_cases h1 : logRadius (occurrenceLoop i) ∈ Ico (0 : ℝ) 1
      · rw [hG, indicator_of_mem (show (logRadius (occurrenceLoop i), loopSpan (occurrenceLoop i)) ∈ Prod.fst ⁻¹' Ico (0 : ℝ) 1 from h1)]
        exact span_bound (hΓ i hi) h1
      · rw [hG, indicator_of_notMem (show (logRadius (occurrenceLoop i), loopSpan (occurrenceLoop i)) ∉ Prod.fst ⁻¹' Ico (0 : ℝ) 1 from h1)]
        exact bot_le
    · rw [indicator_of_notMem hi]; exact bot_le
  have hmo : ∀ n : ℕ, Measurable (Sm (out (Real.exp n) lw)) := fun n => measurable_Sm (measurable_lw.indicator (measurableSet_in _).compl)
  have hFe : ∀ Γ, Sm F Γ = 4 * Sm lw Γ + ∑' n : ℕ, ENNReal.ofReal (Real.exp (sb * (n + 1))) * Sm (out (Real.exp n) lw) Γ := fun Γ => by
    rw [hF, Sm_add, Sm_smul, Sm_tsum]
    simp only [Sm_smul]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hle)
  simp only [hFe]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left ((measurable_Sm measurable_lw).const_mul _),
    lintegral_const_mul _ (measurable_Sm measurable_lw), lintegral_tsum fun n => ((hmo n).const_mul _).aemeasurable]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top hC hb), ?_⟩)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hC geo_sum) ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [lintegral_const_mul _ (hmo n)]
  calc _ ≤ ENNReal.ofReal (Real.exp (sb * (n + 1))) * (C * ENNReal.ofReal ((Real.exp n / 2) ^ (-bb))) := mul_le_mul_right (ht _ (Real.exp_pos _)) _
    _ = _ := by ring

#print axioms span_moment
end CriticalFK.P618
