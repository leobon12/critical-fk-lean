import CriticalFK.P290Extr

/-! P290, 32: limits of integrals against the weights of the samples. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41

/-- Bounded up to a small part: the integrals converge. -/
theorem lint_lim {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q] {f Z : ℕ → Ω → ℝ≥0∞} {f₀ : Ω → ℝ≥0∞} {K C : ℝ≥0∞} {r : ℕ → ℝ≥0∞}
    (hf : ∀ n, AEMeasurable (f n) Q) (hK : K ≠ ⊤) (hC : C ≠ ⊤) (h0 : ∀ᵐ x ∂Q, f₀ x ≤ K) (hb : ∀ᶠ n in atTop, ∀ᵐ x ∂Q, f n x ≤ K + r n * Z n x)
    (hZ : ∀ᶠ n in atTop, ∫⁻ x, Z n x ∂Q ≤ C) (hZm : ∀ n, AEMeasurable (Z n) Q) (hr : Tendsto r atTop (𝓝 0)) (hl : ∀ᵐ x ∂Q, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x))) :
    Tendsto (fun n => ∫⁻ x, f n x ∂Q) atTop (𝓝 (∫⁻ x, f₀ x ∂Q)) := by
  have h1 : Tendsto (fun n => ∫⁻ x, min (f n x) K ∂Q) atTop (𝓝 (∫⁻ x, f₀ x ∂Q)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun _ => K) (fun n => (hf n).min aemeasurable_const) (fun n => ae_of_all _ fun x => min_le_right _ _) ?_ ?_
    · rw [lintegral_const]; exact ENNReal.mul_ne_top hK (measure_ne_top _ _)
    · filter_upwards [hl, h0] with x a b
      have := a.min (tendsto_const_nhds (x := K))
      rwa [min_eq_left b] at this
  have h2 : Tendsto (fun n => ∫⁻ x, min (f n x) K ∂Q + r n * C) atTop (𝓝 (∫⁻ x, f₀ x ∂Q)) := by
    have := h1.add (ENNReal.Tendsto.mul_const hr (Or.inr hC) (b := C))
    rwa [zero_mul, add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 (Eventually.of_forall fun n => lintegral_mono fun x => min_le_left _ _) ?_
  filter_upwards [hb, hZ] with n a b
  calc ∫⁻ x, f n x ∂Q ≤ ∫⁻ x, min (f n x) K + r n * Z n x ∂Q := lintegral_mono_ae (a.mono fun x hx => by
        rcases le_total (f n x) K with h | h
        · rw [min_eq_left h]; exact self_le_add_right _ _
        · rw [min_eq_right h]; exact hx)
    _ = ∫⁻ x, min (f n x) K ∂Q + r n * ∫⁻ x, Z n x ∂Q := by
        rw [lintegral_add_left' ((hf n).min aemeasurable_const), lintegral_const_mul'' _ (hZm n)]
    _ ≤ _ := by gcongr

/-- Small powers. -/
theorem rpow_small {x : ℝ≥0∞} {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 3 / 4) : x ^ r ≤ 1 + ENNReal.ofReal (4 * r / 3) * x ^ (3 / 4 : ℝ) := by
  rcases h0.eq_or_lt with rfl | h0
  · simp
  by_cases hx : x = ⊤
  · subst hx
    rw [ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 3 / 4), ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne', add_top]; exact le_top
  lift x to ℝ≥0 using hx
  have h2 : (x : ℝ) ^ r ≤ 1 + 4 * r / 3 * (x : ℝ) ^ (3 / 4 : ℝ) := by
    have h3 := Real.geom_mean_le_arith_mean2_weighted (w₁ := 4 * r / 3) (w₂ := 1 - 4 * r / 3) (p₁ := (x : ℝ) ^ (3 / 4 : ℝ)) (p₂ := 1)
      (by positivity) (by linarith) (by positivity) zero_le_one (by ring)
    rw [Real.one_rpow, mul_one, mul_one, ← Real.rpow_mul (NNReal.coe_nonneg x), show (3 / 4 : ℝ) * (4 * r / 3) = r by ring] at h3
    have : 0 < 4 * r / 3 := by positivity
    linarith
  have e : ∀ s : ℝ, 0 ≤ s → (x : ℝ≥0∞) ^ s = ENNReal.ofReal ((x : ℝ) ^ s) := fun s hs => by
    rw [← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg x) hs, ENNReal.ofReal_coe_nnreal]
  rw [e _ h0.le, e _ (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
  exact ENNReal.ofReal_le_ofReal h2

variable {Ω : Type} [MeasurableSpace Ω] {θ : ℕ → ℝ} {X : ℕ → Ω → Curve} {Y : Ω → Curve}

theorem rate_two : rate 2 2 = 0 := by rw [rate_disk two_ne_zero]; norm_num

theorem wgt_two {x : Smp Ω} (hx : 0 < x.1.1) : wgt 2 x = ENNReal.ofReal x.1.1⁻¹ := by
  unfold wgt; rw [rate_two, ENNReal.rpow_zero, mul_one, sub_zero, Real.rpow_neg_one]; norm_num

/-- The weights converge. -/
theorem wgt_tendsto (hN : ∀ n, Near (θ n)) (hθ : Tendsto θ atTop (𝓝 2)) {x : Smp Ω} (hx : 0 < x.1.1) (h : Tr θ (fun n => beadShape (θ n) 2 x.1.2) (beadShape 2 2 x.1.2)) :
    Tendsto (fun n => wgt (θ n) x) atTop (𝓝 (wgt 2 x)) := by
  have hr : Tendsto (fun n => rate (θ n) 2) atTop (𝓝 0) := P287.rate_two_tendsto.comp (to_lim2 hN hθ)
  rw [wgt_two hx]
  have h1 : Tendsto (fun n => 2 / θ n * x.1.1 ^ (-1 - rate (θ n) 2)) atTop (𝓝 (2 / 2 * x.1.1 ^ (-1 - (0 : ℝ)))) :=
    (tendsto_const_nhds.div hθ two_ne_zero).mul ((Real.continuousAt_const_rpow hx.ne').tendsto.comp (hr.const_sub (-1)))
  have hp : 0 < (len 2 .left (beadShape 2 2 x.1.2)).toReal := ENNReal.toReal_pos (h.good₀ .left).1.ne' (h.good₀ .left).2.ne
  have h2 : Tendsto (fun n => (len (θ n) .left (beadShape (θ n) 2 x.1.2)).toReal ^ rate (θ n) 2) atTop (𝓝 ((len 2 .left (beadShape 2 2 x.1.2)).toReal ^ (0 : ℝ))) :=
    ((ENNReal.tendsto_toReal (h.good₀ .left).2.ne).comp (h.len .left)).rpow hr (Or.inl hp.ne')
  have h4 : ∀ n, wgt (θ n) x = ENNReal.ofReal (2 / θ n * x.1.1 ^ (-1 - rate (θ n) 2) * (len (θ n) .left (beadShape (θ n) 2 x.1.2)).toReal ^ rate (θ n) 2) := fun n => by
    have h5 : 0 < (len (θ n) .left (beadShape (θ n) 2 x.1.2)).toReal := ENNReal.toReal_pos (h.good n .left).1.ne' (h.good n .left).2.ne
    have h6 := gpos (hN n)
    unfold wgt
    rw [ENNReal.ofReal_mul (p := 2 / θ n * x.1.1 ^ (-1 - rate (θ n) 2)) (by positivity), ← ENNReal.ofReal_rpow_of_pos h5, ENNReal.ofReal_toReal (h.good n .left).2.ne]
  simp only [h4]
  have := ENNReal.tendsto_ofReal (h1.mul h2)
  rwa [Real.rpow_zero, mul_one, sub_zero, Real.rpow_neg_one, div_self two_ne_zero, one_mul] at this

/-- The bound of the weights. -/
theorem wgt_le (hN : ∀ n, Near (θ n)) (hθ : Tendsto θ atTop (𝓝 2)) {α β : ℝ} (hα : 0 < α) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ᶠ n in atTop, 0 ≤ rate (θ n) 2 ∧ rate (θ n) 2 ≤ 3 / 4 ∧
    ∀ x : Smp Ω, x.1.1 ∈ Icc α β → wgt (θ n) x ≤ A + ENNReal.ofReal (4 * rate (θ n) 2 / 3) * (A * len (θ n) .left (beadShape (θ n) 2 x.1.2) ^ (3 / 4 : ℝ)) := by
  have hr : Tendsto (fun n => rate (θ n) 2) atTop (𝓝 0) := P287.rate_two_tendsto.comp (to_lim2 hN hθ)
  refine ⟨ENNReal.ofReal (2 * (α ^ (-1 : ℝ) + α ^ (-2 : ℝ))), ENNReal.ofReal_ne_top, ?_⟩
  filter_upwards [hr.eventually (ge_mem_nhds (show (0 : ℝ) < 3 / 4 by norm_num)), hθ.eventually (lt_mem_nhds one_lt_two)] with n h1 h2
  have h0 : 0 ≤ rate (θ n) 2 := by
    have := gpos (hN n)
    rw [rate_disk this.ne', sub_nonneg, le_div_iff₀ (by positivity)]; nlinarith [(hN n).2]
  refine ⟨h0, h1, fun x hx => ?_⟩
  have hz : 0 < x.1.1 := hα.trans_le hx.1
  have p1 := Real.rpow_pos_of_pos hα (-1)
  have p2 := Real.rpow_pos_of_pos hα (-2)
  have h3 : 2 / θ n * x.1.1 ^ (-1 - rate (θ n) 2) ≤ 2 * (α ^ (-1 : ℝ) + α ^ (-2 : ℝ)) := by
    refine mul_le_mul ?_ ?_ (Real.rpow_nonneg hz.le _) zero_le_two
    · rw [div_le_iff₀ (by linarith)]; linarith
    · have a1 : x.1.1 ^ (-1 - rate (θ n) 2) ≤ α ^ (-1 - rate (θ n) 2) := Real.rpow_le_rpow_of_nonpos hα hx.1 (by linarith)
      rcases le_total α 1 with k | k
      · linarith [Real.rpow_le_rpow_of_exponent_ge hα k (show (-2 : ℝ) ≤ -1 - rate (θ n) 2 by linarith)]
      · linarith [Real.rpow_le_rpow_of_exponent_le k (show -1 - rate (θ n) 2 ≤ (-1 : ℝ) by linarith)]
  unfold wgt
  calc _ ≤ ENNReal.ofReal (2 * (α ^ (-1 : ℝ) + α ^ (-2 : ℝ))) * (1 + ENNReal.ofReal (4 * rate (θ n) 2 / 3) * len (θ n) .left (beadShape (θ n) 2 x.1.2) ^ (3 / 4 : ℝ)) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal h3) (rpow_small h0 h1)
    _ = _ := by ring

end CriticalFK.P290
