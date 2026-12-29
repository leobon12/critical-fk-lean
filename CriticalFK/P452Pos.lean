import CriticalFK.P452Lap

/-! P452, part 4: `n₁ > 0` almost everywhere, from `1/Φ(α,β) - 1/Φ(α+1,β) = (Φ(α+1,β) - Φ(α,β)) / (Φ(α,β) Φ(α+1,β))`, which says that
`(1-e^{-a}) n₁` is the convolution of `(1-e^{-a}) n₃`, `n₁` and `e^{-a} n₁`; and `n₁` charges every neighbourhood of 0. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT MoT.POIA
open scoped ENNReal NNReal Classical

namespace CriticalFK.P452
open CriticalFK.S42 (Masses HasExponent)

variable {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ}

/-! ## `n₁` near 0 -/

theorem ox_pow (k : ℕ) (p : ℝ × ℝ) : ox k k p ≤ k * ox 1 1 p := by
  unfold ox
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := one_add_mul_le_pow (a := Real.exp (-(1 * p.1 + 1 * p.2)) - 1) (by have := Real.exp_pos (-(1 * p.1 + 1 * p.2)); linarith) k
  have h2 : (1 + (Real.exp (-(1 * p.1 + 1 * p.2)) - 1)) ^ k = Real.exp (-(k * p.1 + k * p.2)) := by
    rw [add_sub_cancel, ← Real.exp_nat_mul]; congr 1; ring
  rw [h2] at h1; linarith

theorem near_zero (M : Masses n1 n3 c) {δ : ℝ} (hδ : 0 < δ) : den n1 {p | p.1 < δ ∧ p.2 < δ} ≠ 0 := by
  intro h0
  have h1 : ∀ᵐ p ∂den n1, δ ≤ p.1 + p.2 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, den_quad n1] with p hp hq
    have q1 : 0 < p.1 := hq.1
    have q2 : 0 < p.2 := hq.2
    by_contra h
    exact hp ⟨by linarith, by linarith⟩
  obtain ⟨Φ, f0, f1, f2⟩ := expo M zero_le_one zero_le_one (by norm_num)
  have key : ∀ m : ℕ, Real.exp (m * δ) ≤ m + 1 := fun m => by
    have hk : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    obtain ⟨Ψ, g0, g1, g2⟩ := expo M hk.le hk.le (by linarith)
    have a1 : Ψ ≤ (m + 1 : ℕ) * Φ := by
      have : ∫⁻ p, ox (m + 1 : ℕ) (m + 1 : ℕ) p ∂den n3 ≤ ∫⁻ p, (m + 1 : ℕ) * ox 1 1 p ∂den n3 :=
        lintegral_mono fun p => ox_pow (m + 1) p
      rw [lintegral_const_mul _ (measurable_ox 1 1), g1, f1, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at this
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
    have a2 : Ψ⁻¹ ≤ Real.exp (-(m * δ)) * Φ⁻¹ := by
      have : ∫⁻ p, ex (m + 1 : ℕ) (m + 1 : ℕ) p ∂den n1 ≤ ∫⁻ p, ENNReal.ofReal (Real.exp (-(m * δ))) * ex 1 1 p ∂den n1 := by
        refine lintegral_mono_ae (h1.mono fun p hp => ?_)
        unfold ex
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) m)
        push_cast; linarith
      rw [lintegral_const_mul _ (measurable_ex 1 1), g2, f2, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at this
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
    have a3 : 1 ≤ Real.exp (-(m * δ)) * (m + 1) := by
      have h2 : ((m + 1 : ℕ) * Φ)⁻¹ ≤ Ψ⁻¹ := inv_anti₀ g0 a1
      have h3 := h2.trans a2
      rw [mul_inv, mul_le_mul_iff_left₀ (inv_pos.2 f0), inv_le_iff_one_le_mul₀ hk] at h3
      push_cast at h3; exact h3
    have h4 := mul_le_mul_of_nonneg_left a3 (Real.exp_pos (m * δ)).le
    rwa [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h4
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / δ ^ 2)
  have h2 : 4 < m * δ ^ 2 := (div_lt_iff₀ (by positivity)).1 hm
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have h3 := Real.add_one_le_exp (m * δ / 2)
  have h4 : Real.exp (m * δ) = Real.exp (m * δ / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h5 : (m * δ / 2 + 1) ^ 2 ≤ Real.exp (m * δ / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  have h6 := key m
  rw [h4] at h6
  have h7 : m * 4 < m * (m * δ ^ 2) := mul_lt_mul_of_pos_left h2 hm0
  have h8 : 0 < m * δ := by positivity
  nlinarith

/-! ## The convolution -/

theorem ex_ox (α β : ℝ) {p : ℝ × ℝ} (hp : p ∈ cq) : ex α β p * ox 1 0 p + ex (α + 1) β p = ex α β p := by
  have h1 : ex (α + 1) β p = ex α β p * ex 1 0 p := by rw [ex_mul, add_zero]
  have h2 : ox 1 0 p + ex 1 0 p = 1 := by
    have h := ex_le_one zero_le_one le_rfl hp
    unfold ex at h
    unfold ox ex
    rw [ENNReal.ofReal_le_one] at h
    rw [← ENNReal.ofReal_add (sub_nonneg.2 h) (Real.exp_pos _).le, sub_add_cancel, ENNReal.ofReal_one]
  rw [h1, ← mul_add, h2, mul_one]

theorem ox_add {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {p : ℝ × ℝ} (hp : p ∈ cq) : ox α β p + ex α β p * ox 1 0 p = ox (α + 1) β p := by
  have h1 := ex_le_one hα hβ hp
  have h2 := ex_le_one zero_le_one le_rfl hp
  unfold ex at h1 h2 ⊢
  rw [ENNReal.ofReal_le_one] at h1 h2
  unfold ox
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add (sub_nonneg.2 h1) (mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 h2)),
    mul_sub, mul_one, ← Real.exp_add, show -(α * p.1 + β * p.2) + -(1 * p.1 + 0 * p.2) = -((α + 1) * p.1 + β * p.2) by ring]
  congr 1; ring

theorem lint_w (n : ℝ → ℝ → ℝ≥0∞) {w G : ℝ × ℝ → ℝ≥0∞} (hw : Measurable w) (hG : Measurable G) :
    ∫⁻ p, G p ∂(den n).withDensity w = ∫⁻ p, w p * G p ∂den n := lintegral_withDensity_eq_lintegral_mul _ hw hG

theorem conv_eq (M : Masses n1 n3 c) : (den n1).withDensity (fun p => ex 1 1 p * ox 1 0 p) =
    (((den n1).withDensity (ex 1 1)).conv ((den n1).withDensity (ex 2 1))).conv ((den n3).withDensity fun p => ex 1 1 p * ox 1 0 p) := by
  have mw : Measurable fun p => ex 1 1 p * ox 1 0 p := (measurable_ex 1 1).mul (measurable_ox 1 0)
  -- the Laplace transforms
  have key : ∀ k l : ℕ, ∃ x y Φ Ψ : ℝ, 0 < Φ ∧ 0 < Ψ ∧ Φ ≤ Ψ ∧ x = Ψ - Φ ∧ y = Φ⁻¹ - Ψ⁻¹ ∧
      ∫⁻ p, ex k l p ∂(den n3).withDensity (fun p => ex 1 1 p * ox 1 0 p) = ENNReal.ofReal x ∧
      ∫⁻ p, ex k l p ∂(den n1).withDensity (fun p => ex 1 1 p * ox 1 0 p) = ENNReal.ofReal y ∧
      ∫⁻ p, ex k l p ∂(den n1).withDensity (ex 1 1) = ENNReal.ofReal Φ⁻¹ ∧ ∫⁻ p, ex k l p ∂(den n1).withDensity (ex 2 1) = ENNReal.ofReal Ψ⁻¹ := fun k l => by
    have hk : (0 : ℝ) ≤ k + 1 := by positivity
    have hl : (0 : ℝ) ≤ l + 1 := by positivity
    obtain ⟨Φ, f0, f1, f2⟩ := expo M hk hl (by positivity)
    obtain ⟨Ψ, g0, g1, g2⟩ := expo M (show (0 : ℝ) ≤ k + 1 + 1 by positivity) hl (by positivity)
    have mE := measurable_ex (k + 1) (l + 1)
    have e : ∀ p, ex 1 1 p * ox 1 0 p * ex k l p = ex (k + 1) (l + 1) p * ox 1 0 p := fun p => by
      rw [mul_right_comm, ex_mul, add_comm (1 : ℝ) k, add_comm (1 : ℝ) l]
    have a1 : ENNReal.ofReal Φ + ∫⁻ p, ex k l p ∂(den n3).withDensity (fun p => ex 1 1 p * ox 1 0 p) = ENNReal.ofReal Ψ := by
      rw [lint_w n3 mw (measurable_ex k l), ← f1, ← g1, ← lintegral_add_left (measurable_ox _ _)]
      exact lintegral_congr_ae ((den_quad n3).mono fun p hp => by simp only [e]; exact ox_add hk hl (quad_cq hp))
    have a2 : ∫⁻ p, ex k l p ∂(den n1).withDensity (fun p => ex 1 1 p * ox 1 0 p) + ENNReal.ofReal Ψ⁻¹ = ENNReal.ofReal Φ⁻¹ := by
      rw [lint_w n1 mw (measurable_ex k l), ← f2, ← g2, ← lintegral_add_right _ (measurable_ex _ _)]
      exact lintegral_congr_ae ((den_quad n1).mono fun p hp => by simp only [e]; exact ex_ox _ _ (quad_cq hp))
    have hle : Φ ≤ Ψ := (ENNReal.ofReal_le_ofReal_iff g0.le).1 (a1 ▸ le_self_add)
    refine ⟨_, _, Φ, Ψ, f0, g0, hle, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · rw [ENNReal.ofReal_sub _ f0.le, ← a1, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
    · rw [ENNReal.ofReal_sub _ (inv_pos.2 g0).le, ← a2, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
    · rw [lint_w n1 (measurable_ex 1 1) (measurable_ex k l), ← f2]
      simp only [ex_mul, add_comm (1 : ℝ)]
    · rw [lint_w n1 (measurable_ex 2 1) (measurable_ex k l), ← g2]
      simp only [ex_mul, add_comm (1 : ℝ) l, show (2 : ℝ) + k = k + 1 + 1 by ring]
  have e0 : ∀ p, ex (0 : ℕ) (0 : ℕ) p = 1 := fun p => by simp [ex]
  have fin : ∀ {m : Measure (ℝ × ℝ)} {x : ℝ}, ∫⁻ p, ex (0 : ℕ) (0 : ℕ) p ∂m = ENNReal.ofReal x → IsFiniteMeasure m := fun {m x} h => by
    simp only [e0, lintegral_one] at h
    exact ⟨h ▸ ENNReal.ofReal_lt_top⟩
  obtain ⟨x, y, Φ, Ψ, -, -, -, -, -, h1, h2, h3, h4⟩ := key 0 0
  have i1 := fin h1
  have i2 := fin h2
  have i3 := fin h3
  have i4 := fin h4
  have cc : ∀ {n : ℝ → ℝ → ℝ≥0∞} {w : ℝ × ℝ → ℝ≥0∞}, ∀ᵐ p ∂(den n).withDensity w, p ∈ cq := fun {n w} =>
    (withDensity_absolutelyContinuous _ _).ae_le ((den_quad n).mono fun p hp => quad_cq hp)
  have mcq : MeasurableSet cq := (measurableSet_le measurable_const measurable_fst).inter (measurableSet_le measurable_const measurable_snd)
  have cv : ∀ {m m' : Measure (ℝ × ℝ)} [SFinite m] [SFinite m'], (∀ᵐ p ∂m, p ∈ cq) → (∀ᵐ p ∂m', p ∈ cq) → ∀ᵐ p ∂m.conv m', p ∈ cq := fun {m m'} _ _ h h' => by
    unfold Measure.conv
    refine (ae_map_iff (p := fun p => p ∈ cq) (by fun_prop) mcq).2 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h, Measure.quasiMeasurePreserving_snd.ae h'] with p a b
    exact ⟨add_nonneg a.1 b.1, add_nonneg a.2 b.2⟩
  refine lap_ext cc (cv (cv cc cc) cc) fun k l => ?_
  obtain ⟨x, y, Φ, Ψ, p1, p2, p3, hx, hy, h1, h2, h3, h4⟩ := key k l
  have mE := measurable_ex k l
  have lc : ∀ (m m' : Measure (ℝ × ℝ)) [SFinite m] [SFinite m'], ∫⁻ p, ex k l p ∂m.conv m' = (∫⁻ p, ex k l p ∂m) * ∫⁻ p, ex k l p ∂m' := fun m m' _ _ => by
    rw [Measure.lintegral_conv mE]
    simp only [ex_add]
    simp only [lintegral_const_mul _ mE]
    rw [lintegral_mul_const _ mE]
  rw [lc, lc, h1, h2, h3, h4, ← ENNReal.ofReal_mul (inv_pos.2 p1).le, ← ENNReal.ofReal_mul (mul_pos (inv_pos.2 p1) (inv_pos.2 p2)).le, hx, hy]
  congr 1; field_simp

/-! ## Positivity -/

theorem n1_pos (M : Masses n1 n3 c) : ∀ᵐ p ∂volume.restrict S41.quadrant, n1 p.1 p.2 ≠ 0 := by
  let A : Set (ℝ × ℝ) := {p | n1 p.1 p.2 = 0} ∩ S41.quadrant
  have mA : MeasurableSet A := (M.meas1 (measurableSet_singleton 0)).inter meas_quad
  have hA : den n1 A = 0 := by
    unfold den
    rw [withDensity_apply _ mA]
    refine setLIntegral_eq_zero mA fun p hp => hp.1
  have := den1_sf M
  have := den3_sf M
  have h1 := withDensity_absolutelyContinuous (den n1) (fun p => ex 1 1 p * ox 1 0 p) hA
  have mi : Measurable (A.indicator (1 : ℝ × ℝ → ℝ≥0∞)) := measurable_one.indicator mA
  rw [conv_eq M, ← lintegral_indicator_one mA, Measure.lintegral_conv mi] at h1
  have mw : Measurable fun p => ex 1 1 p * ox 1 0 p := (measurable_ex 1 1).mul (measurable_ox 1 0)
  have h2 := (lintegral_eq_zero_iff (Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ) × (ℝ × ℝ) => A.indicator (1 : ℝ × ℝ → ℝ≥0∞) (q.1 + q.2))
    (mi.comp (measurable_fst.add measurable_snd)))).1 h1
  have h3 : ∀ᵐ s ∂((den n1).withDensity (ex 1 1)).conv ((den n1).withDensity (ex 2 1)), ∀ᵐ x ∂volume.restrict S41.quadrant, s + x ∉ A := by
    filter_upwards [h2] with s hs
    have ms : Measurable fun x => A.indicator (1 : ℝ × ℝ → ℝ≥0∞) (s + x) := mi.comp (measurable_const_add s)
    have h4 := (lintegral_eq_zero_iff ms).1 hs
    rw [Filter.EventuallyEq, ae_withDensity_iff mw] at h4
    unfold den at h4
    rw [ae_withDensity_iff M.meas3] at h4
    filter_upwards [h4, n3_pos M, ae_restrict_mem meas_quad] with x h5 h6 h7 h8
    have q1 : 0 < x.1 := h7.1
    have h9 : ox 1 0 x ≠ 0 := by
      refine (ENNReal.ofReal_pos.2 (sub_pos.2 (Real.exp_lt_one_iff.2 ?_))).ne'
      linarith
    have := h5 h6 (mul_ne_zero (ex_pos 1 1 x).ne' h9)
    rw [indicator_of_mem h8] at this
    exact one_ne_zero this
  have h4 : ∀ k : ℕ, ∃ s : ℝ × ℝ, s.1 < 1 / (k + 1 : ℝ) ∧ s.2 < 1 / (k + 1 : ℝ) ∧ ∀ᵐ x ∂volume.restrict S41.quadrant, s + x ∉ A := fun k => by
    let δ : ℝ := 1 / (k + 1 : ℝ) / 2
    have hδ : 0 < δ := by positivity
    let V : Set (ℝ × ℝ) := {p | p.1 < δ ∧ p.2 < δ}
    have mV : MeasurableSet V := (measurableSet_lt measurable_fst measurable_const).inter (measurableSet_lt measurable_snd measurable_const)
    have pV : ∀ α β, (den n1).withDensity (ex α β) V ≠ 0 := fun α β h => by
      have h5 : den n1 V = 0 := by
        have hac : den n1 ≪ (den n1).withDensity (ex α β) :=
          withDensity_absolutelyContinuous' (measurable_ex α β).aemeasurable (ae_of_all _ fun p => (ex_pos α β p).ne')
        exact hac h
      exact near_zero M hδ h5
    let W : Set (ℝ × ℝ) := {p | p.1 < 1 / (k + 1 : ℝ) ∧ p.2 < 1 / (k + 1 : ℝ)}
    have mW : MeasurableSet W := (measurableSet_lt measurable_fst measurable_const).inter (measurableSet_lt measurable_snd measurable_const)
    have pW : ((den n1).withDensity (ex 1 1)).conv ((den n1).withDensity (ex 2 1)) W ≠ 0 := by
      unfold Measure.conv
      rw [Measure.map_apply (by fun_prop) mW]
      intro h5
      have h6 : (((den n1).withDensity (ex 1 1)).prod ((den n1).withDensity (ex 2 1))) (V ×ˢ V) = 0 := by
        refine measure_mono_null ?_ h5
        rintro ⟨p, q⟩ ⟨⟨a1, a2⟩, b1, b2⟩
        have e : δ + δ = 1 / (k + 1 : ℝ) := add_halves _
        exact ⟨by simp only [Prod.fst_add]; simp only at a1 b1; linarith, by simp only [Prod.snd_add]; simp only at a2 b2; linarith⟩
      rw [Measure.prod_prod] at h6
      exact (mul_ne_zero (pV _ _) (pV _ _)) h6
    have h7 : ∃ᵐ s ∂((den n1).withDensity (ex 1 1)).conv ((den n1).withDensity (ex 2 1)), s ∈ W := fun h => pW (measure_eq_zero_iff_ae_notMem.2 h)
    obtain ⟨s, h8, h9⟩ := (h7.and_eventually h3).exists
    exact ⟨s, h8.1, h8.2, h9⟩
  choose s s1 s2 s3 using h4
  have h5 : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), ∀ k, x - s k ∈ S41.quadrant → x ∉ A := ae_all_iff.2 fun k => by
    have h6 := (ae_restrict_iff' meas_quad).1 (s3 k)
    have h7 := (measurePreserving_sub_right (volume : Measure (ℝ × ℝ)) (s k)).quasiMeasurePreserving.ae h6
    filter_upwards [h7] with x hx h8
    have := hx h8
    rwa [add_sub_cancel] at this
  filter_upwards [ae_restrict_of_ae h5, ae_restrict_mem meas_quad] with x hx hq h0
  have q1 : 0 < x.1 := hq.1
  have q2 : 0 < x.2 := hq.2
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min q1 q2)
  refine hx k ⟨?_, ?_⟩ ⟨h0, hq⟩
  · show 0 < x.1 - (s k).1
    have := s1 k; have := hk.trans_le (min_le_left _ _); linarith
  · show 0 < x.2 - (s k).2
    have := s2 k; have := hk.trans_le (min_le_right _ _); linarith

end CriticalFK.P452
