import CriticalFK.P290Bead
import CriticalFK.P290Chain
import CriticalFK.P284Seen

/-! P290, 5: the measure of one bead of the chain as `γ → 2`: its exponent stays in `(0,∞)`, small beads are small, powers. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41 CriticalFK.P287

/-- The measure of the beads of the chain. -/
abbrev Bd (γ : ℝ) : Measure HField := beadLaw γ (beadWeight γ)

/-- Its index. -/
def ib (γ : ℝ) : ℝ := rate γ (beadWeight γ)

theorem ib_eq {γ : ℝ} (hγ : Near γ) : ib γ = 2 / γ ^ 2 := rate_bead ((Real.sqrt_nonneg 3).trans_lt hγ.1).ne'
theorem gpos {γ : ℝ} (hγ : Near γ) : 0 < γ := (Real.sqrt_nonneg 3).trans_lt hγ.1

theorem ib_half {γ : ℝ} (hγ : Near γ) : 1 / 2 ≤ ib γ := by
  have := gpos hγ
  rw [ib_eq hγ, div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [hγ.2]

theorem ib_tendsto : Tendsto ib lim2 (𝓝 (1 / 2)) := by
  have h : Tendsto (fun γ : ℝ => 2 / γ ^ 2) lim2 (𝓝 (2 / 2 ^ 2)) :=
    (tendsto_const_nhds.div (tendsto_id.pow 2) (by norm_num)).mono_left lim2_le
  norm_num at h
  exact h.congr' (near_lim.mono fun γ hγ => (ib_eq hγ).symm)

theorem ib_ev : ∀ᶠ γ in lim2, Near γ ∧ 1 / 2 ≤ ib γ ∧ ib γ ≤ 9 / 16 := by
  filter_upwards [near_lim, ib_tendsto (Iio_mem_nhds (show (1 / 2 : ℝ) < 9 / 16 by norm_num))] with γ h1 h2
  exact ⟨h1, ib_half h1, le_of_lt h2⟩

theorem shape_pos' (h1 : Q3_lengths) {γ : ℝ} (hγ : Near γ) (s : Side) :
    ∀ᵐ ω ∂noise, 0 < len γ s (beadShape γ (beadWeight γ) ω) ∧ len γ s (beadShape γ (beadWeight γ) ω) < ⊤ := (h1 _ beadW_bead γ hγ s).1

theorem per_pos (h1 : Q3_lengths) {γ : ℝ} (hγ : Near γ) :
    ∀ᵐ ω ∂noise, 0 < per γ (beadShape γ (beadWeight γ) ω) ∧ per γ (beadShape γ (beadWeight γ) ω) < ⊤ := by
  filter_upwards [shape_pos' h1 hγ .left, shape_pos' h1 hγ .right] with ω a b
  exact ⟨lt_of_lt_of_le a.1 (self_le_add_right _ _), ENNReal.add_lt_top.2 ⟨a.2, b.2⟩⟩

/-- The moments of the perimeter are bounded above and below. -/
theorem mom_bounds (h1 : Q3_lengths) (h2 : Q3_limit) : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ γ in lim2,
    ENNReal.ofReal c ≤ ENNReal.ofReal (2 / γ) * mom γ (beadWeight γ) (per γ) ∧
      ENNReal.ofReal (2 / γ) * mom γ (beadWeight γ) (per γ) ≤ ENNReal.ofReal C := by
  have n2 : Near 2 := ⟨sqrt_lt, le_rfl⟩
  have hm : 0 < (mom 2 (beadWeight 2) (len 2 .left)).toReal :=
    ENNReal.toReal_pos (mom_ne (measurable_len 2 .left) (shape_pos' h1 n2 .left)) (mom_lt h1 beadW_bead n2 .left).ne
  set a := (mom 2 (beadWeight 2) (len 2 .left)).toReal
  set b := (mom 2 (beadWeight 2) (len 2 .right)).toReal
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  refine ⟨a / 2, 4 * (a + b + 2), half_pos hm, ?_⟩
  filter_upwards [ib_ev, mom_tendsto h1 h2 beadW_bead .left (Icc_mem_nhds (half_lt_self hm) (lt_add_one a)),
    mom_tendsto h1 h2 beadW_bead .right (Iic_mem_nhds (lt_add_one b))] with γ hγ h3 h4
  have hg := gpos hγ.1
  have f1 := (mom_lt h1 beadW_bead hγ.1 .left).ne
  have f2 := (mom_lt h1 beadW_bead hγ.1 .right).ne
  have g1 : 1 ≤ 2 / γ := by rw [le_div_iff₀ hg]; linarith [hγ.1.2]
  have g2 : 2 / γ ≤ 4 := by
    rw [div_le_iff₀ hg]
    have : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt] <;> norm_num
    linarith [hγ.1.1]
  constructor
  · calc ENNReal.ofReal (a / 2) ≤ mom γ (beadWeight γ) (len γ .left) := by
          rw [← ENNReal.ofReal_toReal f1]; exact ENNReal.ofReal_le_ofReal h3.1
      _ ≤ mom γ (beadWeight γ) (per γ) := lintegral_mono fun ω =>
          ENNReal.rpow_le_rpow (self_le_add_right _ _) (by have := hγ.2.1; unfold ib at this; linarith)
      _ ≤ _ := le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 g1)
  · have h5 : mom γ (beadWeight γ) (per γ) ≤ mom γ (beadWeight γ) (len γ .left) + mom γ (beadWeight γ) (len γ .right) := by
      refine (lintegral_mono fun ω => ENNReal.rpow_add_le_add_rpow _ _ (by have := hγ.2.1; unfold ib at this; linarith)
        (by have := hγ.2.2; unfold ib at this; linarith)).trans (le_of_eq ?_)
      exact lintegral_add_left' (((measurable_len γ .left).comp_aemeasurable (aem_shape γ _)).pow_const _) _
    calc _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal (a + 1) + ENNReal.ofReal (b + 1)) := by
          gcongr
          refine h5.trans (add_le_add ?_ ?_)
          · rw [← ENNReal.ofReal_toReal f1]; exact ENNReal.ofReal_le_ofReal h3.2
          · rw [← ENNReal.ofReal_toReal f2]; exact ENNReal.ofReal_le_ofReal h4
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring

theorem sf (h1 : Q3_lengths) {γ : ℝ} (hγ : Near γ) : SigmaFinite (Bd γ) :=
  sigmaFinite_bead (gpos hγ) (hom_len γ .left) (shape_pos' h1 hγ .left) (by have := ib_half hγ; unfold ib at this; linarith)
    (mom_lt h1 beadW_bead hγ .left)

/-- **The exponent of the perimeter** stays in a compact part of `(0,∞)`; only the lower bound is used. -/
theorem expo_bounds (h1 : Q3_lengths) (h2 : Q3_limit) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ γ in lim2, ∃ Φ : ℝ, c ≤ Φ ∧
    ∫⁻ y, (1 - POIA.nexp (per γ y)) ∂Bd γ = ENNReal.ofReal Φ := by
  obtain ⟨c, C, hc, h3⟩ := mom_bounds h1 h2
  have hG : Tendsto (fun γ => Real.Gamma (1 - ib γ) / ib γ) lim2 (𝓝 (Real.Gamma (1 - 1 / 2) / (1 / 2))) := by
    refine Tendsto.div ?_ ib_tendsto (by norm_num)
    refine (Real.differentiableAt_Gamma fun m => ?_).continuousAt.tendsto.comp (ib_tendsto.const_sub 1)
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    norm_num; linarith
  have hg0 : 0 < Real.Gamma (1 - 1 / 2) / (1 / 2) := by
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 - 1 / 2 by norm_num)
    positivity
  set g := Real.Gamma (1 - 1 / 2) / (1 / 2)
  refine ⟨c * (g / 2), by positivity, ?_⟩
  filter_upwards [h3, ib_ev, hG (Ioi_mem_nhds (half_lt_self hg0))] with γ h4 hγ h5
  have hr0 : 0 < rate γ (beadWeight γ) := by have := hγ.2.1; unfold ib at this; linarith
  have hr1 : rate γ (beadWeight γ) < 1 := by have := hγ.2.2; unfold ib at this; linarith
  have h6 := expo_eq (W := beadWeight γ) (gpos hγ.1) (hom_per γ) (per_pos h1 hγ.1) hr0 hr1 one_pos
  have e : expo (beadLaw γ (beadWeight γ)) (per γ) 1 = ∫⁻ y, (1 - POIA.nexp (per γ y)) ∂Bd γ := by
    unfold expo; simp only [ENNReal.ofReal_one, one_mul]
  rw [e, Real.one_rpow, one_mul] at h6
  set M := ENNReal.ofReal (2 / γ) * mom γ (beadWeight γ) (per γ)
  have hM : M ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h4.2
  have hM' : c ≤ M.toReal := (ENNReal.ofReal_le_iff_le_toReal hM).1 h4.1
  have h5' : g / 2 < Real.Gamma (1 - rate γ (beadWeight γ)) / rate γ (beadWeight γ) := h5
  refine ⟨M.toReal * (Real.Gamma (1 - rate γ (beadWeight γ)) / rate γ (beadWeight γ)), ?_, ?_⟩
  · exact mul_le_mul hM' h5'.le (by positivity) ENNReal.toReal_nonneg
  · rw [h6, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hM]

/-! ## Functions of the perimeter -/

/-- A common density. -/
def den (z : ℝ) : ℝ≥0∞ := if z ≤ 1 then ENNReal.ofReal (z ^ (-25 / 16 : ℝ)) else ENNReal.ofReal (z ^ (-3 / 2 : ℝ))

theorem measurable_den : Measurable den := Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)

theorem den_ge {γ : ℝ} (hγ : 1 / 2 ≤ ib γ ∧ ib γ ≤ 9 / 16) {z : ℝ} (hz : 0 < z) :
    ENNReal.ofReal (z ^ (-1 - rate γ (beadWeight γ))) ≤ den z := by
  have a := hγ.1; have b := hγ.2; unfold ib at a b
  unfold den
  split_ifs with h
  · exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hz h (by linarith))
  · exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (not_le.1 h).le (by linarith))

/-- **Uniform bound** for the integral of a function of the perimeter. -/
theorem lint_per (h1 : Q3_lengths) (h2 : Q3_limit) : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ γ in lim2, ∀ F : ℝ≥0∞ → ℝ≥0∞, Measurable F →
    ∫⁻ h, F (per γ h) ∂Bd γ ≤ C * ∫⁻ z in Ioi 0, F (ENNReal.ofReal z) * den z := by
  obtain ⟨c, C, hc, h3⟩ := mom_bounds h1 h2
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_lt_top, ?_⟩
  filter_upwards [h3, ib_ev] with γ h4 hγ F hF
  rw [lint_hom (gpos hγ.1) (hom_per γ) (per_pos h1 hγ.1) hF]
  exact mul_le_mul' h4.2 (setLIntegral_mono' measurableSet_Ioi fun z hz => mul_le_mul' le_rfl (den_ge hγ.2 hz))

/-- The weight of a perimeter in the tight sums. -/
def wt (z : ℝ≥0∞) : ℝ≥0∞ := z ^ (3 / 4 : ℝ) + z

theorem measurable_wt : Measurable wt := (measurable_id.pow_const _).add measurable_id

theorem nexp_le (x : ℝ≥0∞) : 1 - POIA.nexp x ≤ x := by simpa using one_sub_mul 1 x

theorem wt_int : ∫⁻ z in Ioi 0, (1 - POIA.nexp (wt (ENNReal.ofReal z))) * den z < ⊤ := by
  have hU : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hU]
  refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
  · calc _ ≤ ∫⁻ z in Ioc (0 : ℝ) 1, 2 * ENNReal.ofReal (z ^ ((3 / 16 : ℝ) - 1)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun z hz => ?_
          have hz0 : (0 : ℝ) < z := hz.1
          have e1 : wt (ENNReal.ofReal z) ≤ 2 * ENNReal.ofReal (z ^ (3 / 4 : ℝ)) := by
            unfold wt
            rw [ENNReal.ofReal_rpow_of_pos hz0, two_mul]
            gcongr
            calc z = z ^ (1 : ℝ) := (Real.rpow_one z).symm
              _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hz0 hz.2 (by norm_num)
          calc _ ≤ 2 * ENNReal.ofReal (z ^ (3 / 4 : ℝ)) * ENNReal.ofReal (z ^ (-25 / 16 : ℝ)) := by
                gcongr
                · exact (nexp_le _).trans e1
                · unfold den; rw [ite_eq_left hz.2]
            _ = _ := by
                rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hz0]; norm_num
      _ < ⊤ := by
          rw [lintegral_const_mul _ (by fun_prop), lint_head (by norm_num) zero_le_one]
          exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
  · calc _ ≤ ∫⁻ z in Ioi (1 : ℝ), ENNReal.ofReal (z ^ (-1 - (1 / 2 : ℝ))) := by
          refine setLIntegral_mono' measurableSet_Ioi fun z hz => ?_
          have : ¬ z ≤ 1 := not_le.2 hz
          unfold den; rw [ite_eq_right this]
          refine (mul_le_of_le_one_left zero_le tsub_le_self).trans (le_of_eq ?_); norm_num
      _ < ⊤ := by rw [lint_tail (by norm_num) one_pos]; exact ENNReal.ofReal_lt_top

/-- **The sums of the weights are tight.** -/
theorem wt_small (h1 : Q3_lengths) (h2 : Q3_limit) {δ : ℝ≥0∞} (hδ : 0 < δ) : ∃ e : ℝ≥0∞, 0 < e ∧ e ≤ 1 ∧ ∀ᶠ γ in lim2,
    ∫⁻ h, (1 - POIA.nexp (e * wt (per γ h))) ∂Bd γ ≤ δ := by
  obtain ⟨C, hC, h3⟩ := lint_per h1 h2
  have ht : Tendsto (fun n : ℕ => C * ∫⁻ z in Ioi 0, (1 - POIA.nexp ((n + 1 : ℝ≥0∞)⁻¹ * wt (ENNReal.ofReal z))) * den z) atTop (𝓝 (C * 0)) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr hC.ne)
    have e0 : (0 : ℝ≥0∞) = ∫⁻ _z in Ioi (0 : ℝ), 0 := by simp
    rw [e0]
    refine tendsto_lintegral_of_dominated_convergence' (fun z => (1 - POIA.nexp (wt (ENNReal.ofReal z))) * den z) (fun n => ?_) (fun n => ?_)
      wt_int.ne ?_
    · exact ((measurable_const.sub (measurable_nexp.comp (measurable_const.mul (measurable_wt.comp ENNReal.measurable_ofReal)))).mul measurable_den).aemeasurable
    · refine Eventually.of_forall fun z => ?_
      show (1 - POIA.nexp ((n + 1 : ℝ≥0∞)⁻¹ * wt (ENNReal.ofReal z))) * den z ≤ (1 - POIA.nexp (wt (ENNReal.ofReal z))) * den z
      refine mul_le_mul_left ?_ _
      refine tsub_le_tsub_left (POIA.nexp_antitone ?_) _
      exact mul_le_of_le_one_left zero_le (ENNReal.inv_le_one.2 (self_le_add_left _ _))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hz' : (0 : ℝ) < z := hz
      have hw : wt (ENNReal.ofReal z) ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
      have hd : den z ≠ ⊤ := by unfold den; split_ifs <;> exact ENNReal.ofReal_ne_top
      have i1 : Tendsto (fun n : ℕ => (n + 1 : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
        have := (ENNReal.tendsto_inv_nat_nhds_zero).comp (tendsto_add_atTop_nat 1)
        simpa [Function.comp_def] using this
      have i2 := ENNReal.Tendsto.mul_const i1 (Or.inr hw)
      rw [zero_mul] at i2
      have i3 : Tendsto (fun n : ℕ => (n + 1 : ℝ≥0∞)⁻¹ * wt (ENNReal.ofReal z) * den z) atTop (𝓝 0) := by
        have := ENNReal.Tendsto.mul_const (b := den z) i2 (Or.inr hd); rwa [zero_mul] at this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds i3 (fun _ => zero_le) fun n => by
        show _ * _ ≤ _; gcongr; exact nexp_le _
  rw [mul_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (ge_mem_nhds hδ)).exists
  refine ⟨(n + 1 : ℝ≥0∞)⁻¹, ENNReal.inv_pos.2 (by finiteness), ENNReal.inv_le_one.2 (self_le_add_left _ _), ?_⟩
  filter_upwards [h3] with γ h4
  exact (h4 (fun x => 1 - POIA.nexp ((n + 1 : ℝ≥0∞)⁻¹ * wt x)) (measurable_const.sub (measurable_nexp.comp (measurable_const.mul measurable_wt)))).trans hn

end CriticalFK.P290
