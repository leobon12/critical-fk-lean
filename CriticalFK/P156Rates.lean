import CriticalFK.P156Family
import CriticalFK.P156Cost

/-! The rates of the compensation formula, computed. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P156
open F04 S07

variable {p : ℝ} {x : ℝ × ℝ}

lemma beta_integrable (h1 : 1 < p) (h2 : p < 2) :
    IntegrableOn (fun u : ℝ => u ^ (p - 2) / (1 + u) ^ 2) (Ioi 0) := by
  have m : Measurable fun u : ℝ => u ^ (p - 2) / (1 + u) ^ 2 := by fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · have hi : IntegrableOn (fun u : ℝ => u ^ (p - 2)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine Integrable.mono' hi m.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have h0 := Real.rpow_nonneg hu.1.le (p - 2)
    rw [Real.norm_of_nonneg (by positivity)]
    refine div_le_self h0 ?_
    nlinarith [hu.1]
  · have hi : IntegrableOn (fun u : ℝ => u ^ (p - 4)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine Integrable.mono' hi m.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : (0 : ℝ) < u := zero_lt_one.trans hu
    have h0 := Real.rpow_nonneg hu0.le (p - 2)
    have e : u ^ (p - 4) = u ^ (p - 2) / u ^ 2 := by
      rw [show p - 4 = (p - 2) - 2 by ring, Real.rpow_sub hu0 (p - 2) 2, Real.rpow_two]
    rw [Real.norm_of_nonneg (by positivity), e]
    gcongr
    linarith

lemma beta_pos (h1 : 1 < p) (h2 : p < 2) : 0 < betaCost p := by
  unfold betaCost
  change 0 < ∫ u in Ioi (0 : ℝ), u ^ (p - 2) / (1 + u) ^ 2
  rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ (beta_integrable h1 h2)]
  · have : Function.support (fun u : ℝ => u ^ (p - 2) / (1 + u) ^ 2) ∩ Ioi 0 = Ioi 0 := by
      refine inter_eq_right.2 fun u hu => ?_
      have hu0 : (0 : ℝ) < u := hu
      exact (div_pos (Real.rpow_pos_of_pos hu0 _) (by positivity)).ne'
    rw [this]; simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : (0 : ℝ) < u := hu
    exact (div_pos (Real.rpow_pos_of_pos hu0 _) (by positivity)).le

/-- The integrand of the rate at a point of the quadrant. -/
lemma fo_shift (a : Side) (σ p : ℝ) (hx : x ∈ positiveQuadrant) (u : ℝ) :
    fo a σ p (x, x + sw a (u, 0)) / ((x + sw a (u, 0)).1 + (x + sw a (u, 0)).2) ^ 2 / (2 * u ^ 2) =
      if 0 < coordinate a x + u ∧ 0 < σ * u then
        (σ * u) ^ p / (x.1 + x.2 + u) ^ 2 / (2 * u ^ 2) else 0 := by
  have h1 : (x + sw a (u, 0)).1 + (x + sw a (u, 0)).2 = x.1 + x.2 + u := by
    cases a <;> simp [sw] <;> ring
  have h2 : coordinate a (x + sw a (u, 0) - x) = u := by
    rw [add_sub_cancel_left, coordinate_sw]
  have h3 : x + sw a (u, 0) ∈ positiveQuadrant ↔ 0 < coordinate a x + u := by
    cases a
    · exact ⟨fun h => h.1, fun h => ⟨h, by simpa [sw] using hx.2⟩⟩
    · exact ⟨fun h => h.2, fun h => ⟨by simpa [sw] using hx.1, h⟩⟩
  rw [h1, fo]
  simp only [h2, h3, hx, true_and]
  split_ifs <;> simp

lemma coordinate_pos (a : Side) (hx : x ∈ positiveQuadrant) : 0 < coordinate a x := by
  cases a
  · exact hx.1
  · exact hx.2

lemma coordinate_lt (a : Side) (hx : x ∈ positiveQuadrant) : coordinate a x < x.1 + x.2 := by
  cases a
  · change x.1 < _; linarith [hx.2]
  · change x.2 < _; linarith [hx.1]

/-- Upward jumps. -/
theorem Kf_pos (h1 : 1 < p) (h2 : p < 2) (a : Side) (hx : x ∈ positiveQuadrant) :
    Kf a 1 p x = ENNReal.ofReal ((x.1 + x.2) ^ (p - 3) / 2 * betaCost p) := by
  set S := x.1 + x.2
  have hS : 0 < S := add_pos hx.1 hx.2
  have hl := coordinate_pos a hx
  have e1 : ∀ u : ℝ, ENNReal.ofReal (fo a 1 p (x, x + sw a (u, 0)) /
      ((x + sw a (u, 0)).1 + (x + sw a (u, 0)).2) ^ 2 / (2 * u ^ 2)) =
      (Ioi (0 : ℝ)).indicator (fun u => ENNReal.ofReal (1 / 2 * (u ^ (p - 2) / (S + u) ^ 2))) u := by
    intro u
    rw [fo_shift a 1 p hx, show x.1 + x.2 + u = S + u from rfl]
    by_cases hu : 0 < u
    · rw [ite_eq_left ⟨by linarith, by linarith⟩, indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hu),
        one_mul, Real.rpow_sub hu, Real.rpow_two]
      congr 1; field_simp
    · rw [ite_eq_right fun h => hu (by simpa using h.2),
        indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from hu), ENNReal.ofReal_zero]
  unfold Kf
  simp only [e1]
  rw [lintegral_indicator measurableSet_Ioi]
  have e2 : ∀ v : ℝ, 0 < v → S ^ (p - 3) * (v ^ (p - 2) / (1 + v) ^ 2) =
      S * ((S * v) ^ (p - 2) / (S + S * v) ^ 2) := fun v hv => by
    rw [Real.mul_rpow hS.le hv.le, show p - 3 = (p - 2) - 1 by ring, Real.rpow_sub hS, Real.rpow_one]
    have : 0 < 1 + v := by linarith
    field_simp
  have hc := integral_comp_mul_left_Ioi (fun u : ℝ => u ^ (p - 2) / (S + u) ^ 2) 0 hS
  rw [mul_zero, smul_eq_mul] at hc
  have hval : ∫ u in Ioi (0 : ℝ), u ^ (p - 2) / (S + u) ^ 2 = S ^ (p - 3) * betaCost p := by
    unfold betaCost
    change _ = _ * ∫ u in Ioi (0 : ℝ), u ^ (p - 2) / (1 + u) ^ 2
    rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioi fun v hv => e2 v hv,
      integral_const_mul, hc]
    field_simp
  have hint : IntegrableOn (fun u : ℝ => u ^ (p - 2) / (S + u) ^ 2) (Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ => u ^ (p - 2) / (S + u) ^ 2) 0 hS)
    rw [mul_zero] at this
    refine this.1 ?_
    refine IntegrableOn.congr_fun ((beta_integrable h1 h2).const_mul (S ^ (p - 3) / S)) (fun v hv => ?_)
      measurableSet_Ioi
    have h3 := e2 v hv
    change S ^ (p - 3) / S * (v ^ (p - 2) / (1 + v) ^ 2) = (S * v) ^ (p - 2) / (S + S * v) ^ 2
    rw [div_mul_eq_mul_div, h3]; field_simp
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _) ?_, integral_const_mul, hval]
  · congr 1; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : (0 : ℝ) < u := hu
    have := Real.rpow_nonneg hu0.le (p - 2)
    simp only [Pi.zero_apply]; positivity

/-- Downward jumps. -/
theorem Kf_neg (h1 : 1 < p) (a : Side) (hx : x ∈ positiveQuadrant) :
    Kf a (-1) p x = ENNReal.ofReal (1 / 2 *
      ∫ u in (0 : ℝ)..coordinate a x, u ^ (p - 2) / (x.1 + x.2 - u) ^ 2) := by
  set S := x.1 + x.2
  set l := coordinate a x with hld
  have hl : 0 < l := coordinate_pos a hx
  have hlS : l < S := coordinate_lt a hx
  have e1 : ∀ u : ℝ, ENNReal.ofReal (fo a (-1) p (x, x + sw a (-u, 0)) /
      ((x + sw a (-u, 0)).1 + (x + sw a (-u, 0)).2) ^ 2 / (2 * (-u) ^ 2)) =
      (Ioo (0 : ℝ) l).indicator (fun u => ENNReal.ofReal (1 / 2 * (u ^ (p - 2) / (S - u) ^ 2))) u := by
    intro u
    rw [fo_shift a (-1) p hx]
    by_cases hu : u ∈ Ioo 0 l
    · have hu0 : 0 < u := hu.1
      have hS' : 0 < S - u := by linarith [hu.2]
      rw [ite_eq_left ⟨by linarith [hu.2], by linarith⟩, indicator_of_mem hu,
        show -1 * -u = u by ring, Real.rpow_sub hu0, Real.rpow_two,
        show x.1 + x.2 + -u = S - u by ring]
      congr 1; field_simp
    · rw [ite_eq_right fun h => hu ⟨by linarith [h.2], by linarith [h.1]⟩, indicator_of_notMem hu,
        ENNReal.ofReal_zero]
  unfold Kf
  rw [← lintegral_neg_eq_self]
  simp only [e1]
  rw [lintegral_indicator measurableSet_Ioo]
  have hint : IntegrableOn (fun u : ℝ => u ^ (p - 2) / (S - u) ^ 2) (Ioo 0 l) := by
    have hi : IntegrableOn (fun u : ℝ => 1 / (S - l) ^ 2 * u ^ (p - 2)) (Ioo 0 l) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hl.le).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
    refine Integrable.mono' hi (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have h0 := Real.rpow_nonneg hu.1.le (p - 2)
    have h3 : 0 < S - l := by linarith
    rw [Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
    gcongr
    exact hu.2.le
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _) ?_, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hl.le]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have := Real.rpow_nonneg hu.1.le (p - 2)
  simp only [Pi.zero_apply]; positivity

/-- Both sides, upwards. -/
theorem rate_pos (h1 : 1 < p) (h2 : p < 2) (hx : x ∈ positiveQuadrant) :
    Kf .left 1 p x + Kf .right 1 p x = ENNReal.ofReal (1 / (x.1 + x.2) ^ 2) *
      (ENNReal.ofReal (betaCost p) * ENNReal.ofReal ((x.1 + x.2) ^ (p - 1))) := by
  have hS : 0 < x.1 + x.2 := add_pos hx.1 hx.2
  have hb := beta_pos h1 h2
  have h3 := Real.rpow_nonneg hS.le (p - 3)
  rw [Kf_pos h1 h2 _ hx, Kf_pos h1 h2 _ hx, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hb.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show p - 3 = (p - 1) - 2 by ring, Real.rpow_sub hS, Real.rpow_two]
  field_simp; ring

/-- Both sides, downwards. -/
theorem rate_neg (h1 : 1 < p) (hx : x ∈ positiveQuadrant) :
    Kf .left (-1) p x + Kf .right (-1) p x = ENNReal.ofReal (1 / (x.1 + x.2) ^ 2) *
      ENNReal.ofReal (negRate (p - 2) x) := by
  have hS : 0 < x.1 + x.2 := add_pos hx.1 hx.2
  have h0 : ∀ l : ℝ, 0 < l → 0 ≤ 1 / 2 * ∫ u in (0 : ℝ)..l, u ^ (p - 2) / (x.1 + x.2 - u) ^ 2 :=
    fun l hl => mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hl.le fun u hu => by
      have := Real.rpow_nonneg hu.1 (p - 2); positivity)
  rw [Kf_neg h1 _ hx, Kf_neg h1 _ hx, ← ENNReal.ofReal_add (h0 _ (coordinate_pos _ hx))
    (h0 _ (coordinate_pos _ hx)), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold negRate
  change 1 / 2 * (∫ u in (0 : ℝ)..x.1, _) + 1 / 2 * (∫ u in (0 : ℝ)..x.2, _) = _
  field_simp

end CriticalFK.P156
