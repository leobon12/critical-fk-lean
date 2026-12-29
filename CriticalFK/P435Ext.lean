import CriticalFK.P435EightB
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! P435, second cut, part 27: approximation of integrable weights by windows, and the limit of the functional of Q8 for all integrable weights. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open CriticalFK.S41 (len bank moveStart D2 D3 sideLens beadBy quadrant state Window1)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435

/-- The distance of two weights. -/
def ed (κ φ : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ := (κ x - φ x) + (φ x - κ x)

theorem measurable_ed {κ φ : ℝ → ℝ≥0∞} (h : Measurable κ) (h' : Measurable φ) : Measurable (ed κ φ) := (h.sub h').add (h'.sub h)
theorem le_ed (κ φ : ℝ → ℝ≥0∞) (x : ℝ) : κ x ≤ φ x + ed κ φ x := by
  unfold ed
  calc κ x ≤ φ x + (κ x - φ x) := le_add_tsub
    _ ≤ _ := by gcongr; exact le_self_add
theorem le_ed' (κ φ : ℝ → ℝ≥0∞) (x : ℝ) : φ x ≤ κ x + ed κ φ x := by
  unfold ed
  calc φ x ≤ κ x + (φ x - κ x) := le_add_tsub
    _ ≤ _ := by gcongr; exact le_add_self

theorem ed_real {k p : ℝ} (hk : 0 ≤ k) (hp : 0 ≤ p) : (ENNReal.ofReal k - ENNReal.ofReal p) + (ENNReal.ofReal p - ENNReal.ofReal k) = ENNReal.ofReal |k - p| := by
  rw [← ENNReal.ofReal_sub _ hp, ← ENNReal.ofReal_sub _ hk]
  rcases le_total k p with h | h
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), zero_add, abs_of_nonpos (sub_nonpos.2 h), neg_sub]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), add_zero, abs_of_nonneg (sub_nonneg.2 h)]

/-- **Density of the windows.** -/
theorem exists_win {κ : ℝ → ℝ≥0∞} (hκ : Measurable κ) (hf : ∫⁻ x in Ioi 0, κ x ≠ ⊤) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ φ : Window1, ∫⁻ x in Ioi 0, ed κ (en φ) x ≤ η := by
  have h2 : η / 2 ≠ 0 := (ENNReal.half_pos hη).ne'
  -- cut off near 0
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∫⁻ x in Ioc 0 δ, κ x ≤ η / 2 := by
    have h1 : Tendsto (fun n : ℕ => (volume.restrict (Ioi (0 : ℝ))) (Iic (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have e : ∀ n : ℕ, (volume.restrict (Ioi (0 : ℝ))) (Iic (1 / ((n : ℝ) + 1))) = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n => by
        rw [Measure.restrict_apply measurableSet_Iic, inter_comm, Ioi_inter_Iic, Real.volume_Ioc, sub_zero]
      simp only [e]
      have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [ENNReal.ofReal_zero] at this
    have h3 := tendsto_setLIntegral_zero hf h1
    obtain ⟨n, hn⟩ := (h3.eventually (gt_mem_nhds (pos_iff_ne_zero.2 h2))).exists
    refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
    rw [Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic] at hn
    exact hn.le
  let f : ℝ → ℝ := (Ioi δ).indicator fun x => (κ x).toReal
  have mf : Measurable f := hκ.ennreal_toReal.indicator measurableSet_Ioi
  have hfi : Integrable f := by
    refine (integrable_indicator_iff measurableSet_Ioi).2 (integrable_toReal_of_lintegral_ne_top hκ.aemeasurable ?_)
    exact ne_top_of_le_ne_top hf (lintegral_mono_set (Ioi_subset_Ioi δ0.le))
  obtain ⟨g, g1, g2, g3, -⟩ := hfi.exists_hasCompactSupport_lintegral_sub_le h2
  let j : ℝ → ℝ := fun x => min 1 (max 0 (2 * x / δ - 1))
  have jc : Continuous j := continuous_const.min (continuous_const.max (by fun_prop))
  have j0 : ∀ x, 0 ≤ j x := fun x => le_min zero_le_one (le_max_left _ _)
  have j1 : ∀ x, j x ≤ 1 := fun x => min_le_left _ _
  have jz : ∀ x, x < δ / 2 → j x = 0 := fun x hx => by
    have : 2 * x / δ - 1 ≤ 0 := by rw [sub_nonpos, div_le_one δ0]; linarith
    show min 1 (max 0 (2 * x / δ - 1)) = 0
    rw [max_eq_left this, min_eq_right zero_le_one]
  have jo : ∀ x, δ < x → j x = 1 := fun x hx => by
    have : 1 ≤ 2 * x / δ - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ δ0]; linarith
    show min 1 (max 0 (2 * x / δ - 1)) = 1
    rw [max_eq_right (zero_le_one.trans this), min_eq_left this]
  have hs : tsupport (fun x => max (g x) 0 * j x) ⊆ tsupport g ∩ Ici (δ / 2) := by
    refine closure_minimal (fun x hx => ⟨subset_tsupport _ fun h => ?_, ?_⟩) ((isClosed_tsupport _).inter isClosed_Ici)
    · exact hx (by simp [h])
    · by_contra h; exact hx (by simp [jz x (not_le.1 h)])
  let φ : Window1 := ⟨fun x => max (g x) 0 * j x, (g3.max continuous_const).mul jc,
    g1.of_isClosed_subset (isClosed_tsupport _) (hs.trans inter_subset_left), fun x hx => (half_pos δ0).trans_le (hs hx).2, fun x => mul_nonneg (le_max_right _ _) (j0 x)⟩
  refine ⟨φ, ?_⟩
  have hae : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), κ x < ⊤ := ae_lt_top hκ hf
  calc ∫⁻ x in Ioi 0, ed κ (en φ) x ≤ ∫⁻ x in Ioi 0, ((Iic δ).indicator κ x + ‖f x - g x‖ₑ) := by
        refine lintegral_mono_ae (hae.mono fun x hx => ?_)
        by_cases h : δ < x
        · have e1 : f x = (κ x).toReal := indicator_of_mem (show x ∈ Ioi δ from h) _
          have e2 : en φ x = ENNReal.ofReal (max (g x) 0) := by
            show ENNReal.ofReal (max (g x) 0 * j x) = _
            rw [jo x h, mul_one]
          rw [indicator_of_notMem (show x ∉ Iic δ from not_le.2 h), zero_add, e1]
          unfold ed
          rw [e2, ← ENNReal.ofReal_toReal hx.ne, ed_real ENNReal.toReal_nonneg (le_max_right _ _), ENNReal.toReal_ofReal ENNReal.toReal_nonneg, Real.enorm_eq_ofReal_abs]
          refine ENNReal.ofReal_le_ofReal ?_
          have := abs_max_sub_max_le_abs (κ x).toReal (g x) 0
          rwa [max_eq_left (ENNReal.toReal_nonneg (a := κ x))] at this
        · have e1 : f x = 0 := indicator_of_notMem (show x ∉ Ioi δ from h) _
          rw [indicator_of_mem (show x ∈ Iic δ from not_lt.1 h), e1, zero_sub, enorm_neg, Real.enorm_eq_ofReal_abs]
          refine add_le_add tsub_le_self (tsub_le_self.trans (ENNReal.ofReal_le_ofReal ?_))
          calc max (g x) 0 * j x ≤ max (g x) 0 * 1 := mul_le_mul_of_nonneg_left (j1 x) (le_max_right _ _)
            _ ≤ |g x| := by rw [mul_one]; exact max_le (le_abs_self _) (abs_nonneg _)
    _ = (∫⁻ x in Ioi 0, (Iic δ).indicator κ x) + ∫⁻ x in Ioi 0, ‖f x - g x‖ₑ := lintegral_add_left (hκ.indicator measurableSet_Iic) _
    _ ≤ η / 2 + η / 2 := by
        refine add_le_add ?_ ((setLIntegral_le_lintegral _ _).trans g2)
        rw [setLIntegral_indicator measurableSet_Iic, inter_comm, Ioi_inter_Iic]; exact hδ
    _ = η := ENNReal.add_halves η

/-! ## Limits by approximation -/

theorem small {D ε : ℝ≥0∞} (hD : D ≠ ⊤) (hε : ε ≠ 0) : ∃ η : ℝ≥0∞, η ≠ 0 ∧ η ≠ ⊤ ∧ D * η ≤ ε := by
  have h1 : D + 1 ≠ 0 := by simp
  have h2 : D + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hD, ENNReal.one_ne_top⟩
  have hm : min ε 1 ≠ 0 := (lt_min (pos_iff_ne_zero.2 hε) one_pos).ne'
  have hm' : min ε 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  refine ⟨min ε 1 / (D + 1), ENNReal.div_ne_zero.2 ⟨hm, h2⟩, ENNReal.div_ne_top hm' h1, ?_⟩
  calc D * (min ε 1 / (D + 1)) ≤ (D + 1) * (min ε 1 / (D + 1)) := by gcongr; exact le_self_add
    _ = min ε 1 := ENNReal.mul_div_cancel h1 h2
    _ ≤ ε := min_le_left _ _

theorem approx_lim {a : ℕ → ℝ≥0∞} {A : ℝ≥0∞} (hA : A ≠ ⊤) (h : ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ (b : ℕ → ℝ≥0∞) (b₀ : ℝ≥0∞), Tendsto b atTop (𝓝 b₀) ∧
    (∀ᶠ n in atTop, a n ≤ b n + ε ∧ b n ≤ a n + ε) ∧ A ≤ b₀ + ε ∧ b₀ ≤ A + ε) : Tendsto a atTop (𝓝 A) := by
  refine (ENNReal.tendsto_nhds hA).2 fun ε hε => ?_
  by_cases ht : ε = ⊤
  · refine Eventually.of_forall fun n => ?_
    rw [ht, ENNReal.sub_top, add_top]; exact ⟨zero_le, le_top⟩
  have h3 : ε / 3 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hε.ne', ENNReal.ofNat_ne_top⟩
  have h3' : ε / 3 ≠ ⊤ := ENNReal.div_ne_top ht (by norm_num)
  obtain ⟨b, b₀, h1, h2, h4, h5⟩ := h (ε / 3) h3
  have hb : b₀ ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA, h3'⟩) h5
  have e : ε / 3 + ε / 3 + ε / 3 = ε := ENNReal.add_thirds ε
  filter_upwards [h2, (ENNReal.tendsto_nhds hb).1 h1 (ε / 3) (pos_iff_ne_zero.2 h3)] with n n1 n2
  constructor
  · rw [tsub_le_iff_right]
    calc A ≤ b₀ + ε / 3 := h4
      _ ≤ (b n + ε / 3) + ε / 3 := by gcongr; exact tsub_le_iff_right.1 n2.1
      _ ≤ ((a n + ε / 3) + ε / 3) + ε / 3 := by gcongr; exact n1.2
      _ = a n + (ε / 3 + ε / 3 + ε / 3) := by simp only [add_assoc]
      _ = a n + ε := by rw [e]
  · calc a n ≤ b n + ε / 3 := n1.1
      _ ≤ (b₀ + ε / 3) + ε / 3 := by gcongr; exact n2.2
      _ ≤ ((A + ε / 3) + ε / 3) + ε / 3 := by gcongr
      _ = A + (ε / 3 + ε / 3 + ε / 3) := by simp only [add_assoc]
      _ = A + ε := by rw [e]

/-! ## The functional is increasing and additive -/

variable {w₁ : Win} {B : HField → ℝ≥0∞} {b : ℝ≥0∞}

theorem Wt_add (hB : Measurable B) {ψ ψ' : ℝ → ℝ≥0∞} (h : Measurable ψ) (h1 : ℝ → ℝ≥0∞) (hh : ∀ m, h1 m ≤ ψ m + ψ' m) (k : HField) :
    Wt w₁ B h1 k ≤ Wt w₁ B ψ k + Wt w₁ B ψ' k := by
  have m1 : Measurable fun t : ℝ => w₁.fn (ENNReal.ofReal t) * B (moveStart 2 .right t k) * ψ ((len 2 .right k).toReal - t) :=
    ((w₁.cont.measurable.comp ENNReal.measurable_ofReal).mul (hB.comp (meas_move1 k))).mul (h.comp (measurable_const.sub measurable_id))
  unfold Wt
  rw [← lintegral_add_left m1]
  exact lintegral_mono fun t => (mul_le_mul_right (hh _) _).trans_eq (mul_add _ _ _)

theorem UU_ψ (hB : Measurable B) (l : ℝ) {κ : ℝ → ℝ≥0∞} (hκ : Measurable κ) {ψ ψ' : ℝ → ℝ≥0∞} (h : Measurable ψ) {h1 : ℝ → ℝ≥0∞} (hh : ∀ m, h1 m ≤ ψ m + ψ' m) :
    UU w₁ B l κ h1 ≤ UU w₁ B l κ ψ + UU w₁ B l κ ψ' := by
  have m1 : Measurable fun k => ENNReal.ofReal l⁻¹ * (ENNReal.ofReal ((len 2 .left k).toReal ^ (1 / 2 : ℝ)) * κ ((len 2 .left k).toReal / l)) :=
    measurable_const.mul ((ENNReal.measurable_ofReal.comp ((meas_rl .left).pow_const _)).mul (hκ.comp ((meas_rl .left).div_const _)))
  have m2 : Measurable fun k => (ENNReal.ofReal l⁻¹ * (ENNReal.ofReal ((len 2 .left k).toReal ^ (1 / 2 : ℝ)) * κ ((len 2 .left k).toReal / l))) * Wt w₁ B ψ k := m1.mul (measurable_Wt w₁ hB h)
  unfold UU
  rw [← lintegral_add_left m2]
  exact lintegral_mono fun k => (mul_le_mul_right (Wt_add hB h h1 hh k) _).trans_eq (mul_add _ _ _)

theorem UU_κ (hB : Measurable B) (l : ℝ) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) {κ κ' : ℝ → ℝ≥0∞} (h : Measurable κ) {h1 : ℝ → ℝ≥0∞} (hh : ∀ m, h1 m ≤ κ m + κ' m) :
    UU w₁ B l h1 ψ ≤ UU w₁ B l κ ψ + UU w₁ B l κ' ψ := by
  have m1 : Measurable fun k => ENNReal.ofReal l⁻¹ * (ENNReal.ofReal ((len 2 .left k).toReal ^ (1 / 2 : ℝ)) * κ ((len 2 .left k).toReal / l)) :=
    measurable_const.mul ((ENNReal.measurable_ofReal.comp ((meas_rl .left).pow_const _)).mul (h.comp ((meas_rl .left).div_const _)))
  have m2 : Measurable fun k => (ENNReal.ofReal l⁻¹ * (ENNReal.ofReal ((len 2 .left k).toReal ^ (1 / 2 : ℝ)) * κ ((len 2 .left k).toReal / l))) * Wt w₁ B ψ k := m1.mul (measurable_Wt w₁ hB hψ)
  unfold UU
  rw [← lintegral_add_left m2]
  refine lintegral_mono fun k => ?_
  refine (mul_le_mul_left (mul_le_mul_right (mul_le_mul_right (hh _) _) _) _).trans_eq ?_
  ring

theorem WW_ψ (hB : Measurable B) {ψ ψ' : ℝ → ℝ≥0∞} (h : Measurable ψ) {h1 : ℝ → ℝ≥0∞} (hh : ∀ m, h1 m ≤ ψ m + ψ' m) : WW w₁ B h1 ≤ WW w₁ B ψ + WW w₁ B ψ' := by
  unfold WW
  rw [← lintegral_add_left (measurable_WWF hB h)]
  exact lintegral_mono fun k => (mul_le_mul_right (hh _) _).trans_eq (mul_add _ _ _)

theorem int_ψ {ψ ψ' : ℝ → ℝ≥0∞} (h : Measurable ψ) {h1 : ℝ → ℝ≥0∞} (hh : ∀ m, h1 m ≤ ψ m + ψ' m) : ∫⁻ m in Ioi 0, h1 m ≤ (∫⁻ m in Ioi 0, ψ m) + ∫⁻ m in Ioi 0, ψ' m := by
  rw [← lintegral_add_left h]; exact lintegral_mono fun m => hh m

end CriticalFK.P435
