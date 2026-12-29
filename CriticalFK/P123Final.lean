import CriticalFK.P123Strip
import CriticalFK.P123Occupation
import CriticalFK.P123Series

/-!
# P123: the occupation estimate of Proposition 4.10, and the three final theorems
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P123

open CriticalFK.S04

/-! ## The critical value, by Fatou -/

theorem measurable_shape (h2 : CriticalFK.S04.U4_2_untilted_limit) {γ : ℝ} (hγ : Subcritical γ ∨ γ = 2) :
    Measurable (shapePerimeter γ) :=
  (Measure.measurable_coe MeasurableSet.univ).comp (h2.2.1 γ hγ).2.1

theorem inMeasure (h2 : CriticalFK.S04.U4_2_untilted_limit) :
    TendstoInMeasure stripNoiseLaw (fun γ ω => (shapePerimeter γ ω).toReal) (𝓝[<] (2 : ℝ))
      fun ω => (shapePerimeter 2 ω).toReal := by
  have h := h2.2.2.2.2.2.1
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (ε / 2) (by positivity))
    (fun _ => zero_le) fun γ => measure_mono fun ω hω => ?_
  have : ε ≤ dist (shapePerimeter γ ω).toReal (shapePerimeter 2 ω).toReal := hω
  rw [Real.dist_eq] at this
  show ε / 2 < _
  linarith

/-- The bound below the critical value passes to the critical value. -/
theorem critical_neg (h2 : CriticalFK.S04.U4_2_untilted_limit) {γ₀ s : ℝ} (hγ₀ : Subcritical γ₀)
    {C : ℝ≥0∞} (hb : ∀ γ ∈ Ioo γ₀ 2, ∫⁻ ω, shapePerimeter γ ω ^ s ∂stripNoiseLaw ≤ C) :
    ∫⁻ ω, shapePerimeter 2 ω ^ s ∂stripNoiseLaw ≤ C := by
  obtain ⟨g, hg, hae⟩ := (inMeasure h2).exists_seq_tendsto_ae'
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hg.eventually (Ioo_mem_nhdsLT hγ₀.2))
  have hm : ∀ n, g (n + N) ∈ Ioo γ₀ 2 := fun n => hN _ (Nat.le_add_left _ _)
  have hsub : ∀ n, Subcritical (g (n + N)) := fun n => ⟨hγ₀.1.trans (hm n).1, (hm n).2⟩
  have hfin : ∀ᵐ ω ∂stripNoiseLaw, ∀ n, shapePerimeter (g (n + N)) ω ≠ ⊤ :=
    ae_all_iff.2 fun n => ((h2.2.1 _ (Or.inl (hsub n))).2.2).mono fun ω h => h.2.2.2.ne
  have hlim : ∀ᵐ ω ∂stripNoiseLaw, shapePerimeter 2 ω ^ s =
      liminf (fun n => shapePerimeter (g (n + N)) ω ^ s) atTop := by
    filter_upwards [hae, hfin, (h2.2.1 2 (Or.inr rfl)).2.2] with ω a b c
    have h1 := (ENNReal.continuous_ofReal.tendsto _).comp (a.comp (tendsto_add_atTop_nat N))
    have e : (ENNReal.ofReal ∘ ((fun n => (shapePerimeter (g n) ω).toReal) ∘ fun n => n + N)) =
        fun n => shapePerimeter (g (n + N)) ω := by
      funext n
      exact ENNReal.ofReal_toReal (b n)
    rw [e, ENNReal.ofReal_toReal c.2.2.2.ne] at h1
    exact (((ENNReal.continuous_rpow_const (y := s)).tendsto _).comp h1).liminf_eq.symm
  rw [lintegral_congr_ae hlim]
  refine (lintegral_liminf_le fun n => (measurable_shape h2 (Or.inl (hsub n))).pow_const s).trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall fun n => hb _ (hm n))

/-- The window can be made smaller, so that it also avoids the proxy parameter. -/
theorem window {γ₀ : ℝ} (h : γ₀ < 2) : max γ₀ ((S06.gamma0 + 2) / 2) ∈ Ioo S06.gamma0 (2 : ℝ) := by
  have := S06.gamma0_spec.2.1
  exact ⟨lt_max_of_lt_right (by linarith), max_lt h (by linarith)⟩

theorem rpow_le_one_add_rpow {p s : ℝ} (hp : 0 ≤ p) (hps : p ≤ s) (y : ℝ≥0∞) : y ^ p ≤ 1 + y ^ s := by
  rcases le_total y 1 with h | h
  · exact (ENNReal.rpow_le_one h hp).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le h hps).trans le_add_self

/-- **The second clause**: all inverse moments, uniformly up to and including the critical value. -/
theorem inverse_moments (h1 : CriticalFK.S04.L4_1_inverse) (h2 : CriticalFK.S04.U4_2_untilted_limit)
    {q : ℝ} (hq : 0 < q) : ∃ γ₀ ∈ Ioo S06.gamma0 (2 : ℝ), ∃ B > 0, ∀ γ ∈ Ioc γ₀ (2 : ℝ),
      S06.moment stripNoiseLaw (shapePerimeter γ) (-q) ≤ ENNReal.ofReal B := by
  obtain ⟨γ₀, hγ₀, C, hC, hb⟩ := perimeter_neg h1 hq
  have hB : C ≤ ENNReal.ofReal (C.toReal + 1) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hC.ne]
    exact le_self_add
  refine ⟨_, window hγ₀.2, C.toReal + 1, by positivity, fun γ hγ => le_trans ?_ hB⟩
  rcases hγ.2.lt_or_eq with h | rfl
  · exact hb γ ⟨(le_max_left _ _).trans_lt hγ.1, h⟩
  · exact critical_neg h2 hγ₀ hb

/-! ## The denominator of the tilt -/

theorem exponent_eq {γ : ℝ} (hγ : 0 < γ) : exponent γ = 4 / γ ^ 2 - 1 := by
  unfold exponent drift Q QuantumZipper.Qc
  field_simp
  ring

theorem exponent_nonneg {γ : ℝ} (h0 : 0 < γ) (h2 : γ ≤ 2) : 0 ≤ exponent γ := by
  rw [exponent_eq h0, sub_nonneg, le_div_iff₀ (by positivity)]
  nlinarith

/-- Near the critical value the exponent is small. -/
theorem exponent_small {q : ℝ} (hq : 0 < q) : ∃ l < (2 : ℝ), ∀ γ ∈ Ioc l 2, 0 < γ → exponent γ ≤ q := by
  have hc : ContinuousAt (fun γ : ℝ => 4 / γ ^ 2 - 1) 2 :=
    (continuousAt_const.div (continuousAt_id.pow 2) (by norm_num)).sub continuousAt_const
  have h : ∀ᶠ γ in 𝓝 (2 : ℝ), 4 / γ ^ 2 - 1 < q :=
    hc.eventually (Iio_mem_nhds (by norm_num; exact hq))
  obtain ⟨l, u, hl, hs⟩ := mem_nhds_iff_exists_Ioo_subset.1 h
  exact ⟨l, hl.1, fun γ hγ h0 => by rw [exponent_eq h0]; exact (hs ⟨hγ.1, hγ.2.trans_lt hl.2⟩).le⟩

theorem two_le_add {a b : ℝ≥0∞} (h : a * b = 1) : 2 ≤ a + b := by
  have ha0 : a ≠ 0 := fun h0 => by simp [h0] at h
  have hb0 : b ≠ 0 := fun h0 => by simp [h0] at h
  have ha : a ≠ ⊤ := fun h0 => by simp [h0, ENNReal.top_mul hb0] at h
  have hb : b ≠ ⊤ := fun h0 => by simp [h0, ENNReal.mul_top ha0] at h
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  norm_cast at h ⊢
  have h' : (a : ℝ) * b = 1 := by exact_mod_cast h
  have : (2 : ℝ) ≤ a + b := by
    nlinarith [sq_nonneg ((a : ℝ) - b), a.coe_nonneg, b.coe_nonneg]
  exact_mod_cast this

/-- A lower bound for a small positive moment from an inverse moment. -/
theorem moment_low {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Ω → ℝ≥0∞} (hV : Measurable V) (hp : ∀ᵐ ω ∂P, 0 < V ω ∧ V ω < ⊤) {B t : ℝ} (hB : 0 < B)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h : ∫⁻ ω, V ω ^ (-1 : ℝ) ∂P ≤ ENNReal.ofReal B) :
    ENNReal.ofReal (1 + B)⁻¹ ≤ ∫⁻ ω, V ω ^ t ∂P := by
  set L := ENNReal.ofReal (1 + B) with hL
  have hLe : L = 1 + ENNReal.ofReal B := by
    rw [hL, ENNReal.ofReal_add zero_le_one hB.le, ENNReal.ofReal_one]
  have hL0 : L ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hLt : L ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpt : ∀ᵐ ω ∂P, 2 ≤ L * V ω ^ t + L⁻¹ * (1 + V ω ^ (-1 : ℝ)) := by
    filter_upwards [hp] with ω hω
    have h1 : (V ω)⁻¹ ^ t ≤ 1 + (V ω)⁻¹ ^ (1 : ℝ) := rpow_le_one_add_rpow ht0 ht1 _
    rw [ENNReal.inv_rpow, ENNReal.inv_rpow, ← ENNReal.rpow_neg, ← ENNReal.rpow_neg] at h1
    refine le_trans (two_le_add ?_) (add_le_add le_rfl (mul_le_mul_right h1 _))
    rw [mul_mul_mul_comm, ENNReal.mul_inv_cancel hL0 hLt, one_mul, ENNReal.rpow_neg]
    exact ENNReal.mul_inv_cancel (ENNReal.rpow_pos hω.1 hω.2.ne).ne'
      (ENNReal.rpow_ne_top_of_nonneg ht0 hω.2.ne)
  have h2 := lintegral_mono_ae hpt
  rw [lintegral_const, measure_univ, mul_one, lintegral_add_left ((hV.pow_const t).const_mul L),
    lintegral_const_mul L (hV.pow_const t), lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hL0),
    lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one] at h2
  have h3 : L⁻¹ * (1 + ∫⁻ ω, V ω ^ (-1 : ℝ) ∂P) ≤ 1 := by
    refine (mul_le_mul_right (add_le_add le_rfl h) _).trans ?_
    rw [← hLe, ENNReal.inv_mul_cancel hL0 hLt]
  have h4 : (1 : ℝ≥0∞) ≤ L * ∫⁻ ω, V ω ^ t ∂P := by
    have h5 := h2.trans (add_le_add le_rfl h3)
    rw [show (2 : ℝ≥0∞) = 1 + 1 by norm_num] at h5
    exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 h5
  rw [ENNReal.ofReal_inv_of_pos (by positivity)]
  calc L⁻¹ = L⁻¹ * 1 := (mul_one _).symm
    _ ≤ L⁻¹ * (L * ∫⁻ ω, V ω ^ t ∂P) := mul_le_mul_right h4 _
    _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hL0 hLt, one_mul]

/-- **The third clause**: the denominator of the tilt is bounded above and below. -/
theorem tilt_bounds (h1 : CriticalFK.S04.L4_1_inverse) (h2 : CriticalFK.S04.U4_2_untilted_limit) :
    ∃ γ₀ ∈ Ioo S06.gamma0 (2 : ℝ), ∃ c > 0, ∃ C > 0, ∀ γ ∈ Ioc γ₀ (2 : ℝ),
      ENNReal.ofReal c ≤ S06.moment stripNoiseLaw (shapePerimeter γ) (exponent γ) ∧
      S06.moment stripNoiseLaw (shapePerimeter γ) (exponent γ) ≤ ENNReal.ofReal C := by
  have hlp : IsProbabilityMeasure (gaussField hWin latH) := (S03F3.gauss_self S03F3.exists_latH).1
  have hP : IsProbabilityMeasure stripNoiseLaw := by
    show IsProbabilityMeasure (twoSided.prod (gaussField hWin latH)); infer_instance
  obtain ⟨g₁, hg₁, B, hB, hb⟩ := inverse_moments h1 h2 one_pos
  obtain ⟨q, g₂, hq, hg₂, C, hC, hc, -⟩ := h2.2.2.2.2.2.2.1
  obtain ⟨l, hl, hle⟩ := exponent_small (q := min q 1) (lt_min hq one_pos)
  refine ⟨max g₁ (max g₂ l), ⟨lt_max_of_lt_left hg₁.1, max_lt hg₁.2 (max_lt hg₂.2 hl)⟩, (1 + B)⁻¹,
    by positivity, 1 + C.toReal, by positivity, fun γ hγ => ?_⟩
  have k1 : g₁ < γ := (le_max_left _ _).trans_lt hγ.1
  have k2 : g₂ < γ := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hγ.1
  have k3 : l < γ := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hγ.1
  have hs : Subcritical γ ∨ γ = 2 := by
    rcases hγ.2.lt_or_eq with h | h
    · exact Or.inl ⟨hg₂.1.trans k2, h⟩
    · exact Or.inr h
  have h0 : 0 < γ := (Real.sqrt_nonneg _).trans_lt (hg₂.1.trans k2)
  have t0 := exponent_nonneg h0 hγ.2
  have t1 := hle γ ⟨k3, hγ.2⟩ h0
  constructor
  · exact moment_low (measurable_shape h2 hs) ((h2.2.1 γ hs).2.2.mono fun ω h => h.2.2) hB t0
      (t1.trans (min_le_right _ _)) (hb γ ⟨k1, hγ.2⟩)
  · unfold S06.moment
    refine (lintegral_mono fun ω => rpow_le_one_add_rpow t0 (t1.trans (min_le_left _ _))
      (shapePerimeter γ ω)).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_toReal hC.ne]
    refine add_le_add le_rfl (le_trans (lintegral_mono fun ω => ?_) (hc γ ⟨k2, hγ.2⟩))
    exact le_add_self

/-- **U4.10-occupation.** -/
theorem U4_10_occupation_of (h1 : CriticalFK.S04.L4_1_inverse)
    (h2 : CriticalFK.S04.U4_2_untilted_limit) : CriticalFK.S06.U4_10_occupation :=
  ⟨radial_occupation, fun _ hq => inverse_moments h1 h2 hq, tilt_bounds h1 h2⟩

end CriticalFK.P123
