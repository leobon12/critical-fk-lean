import CriticalFK.S42Statements

/-! P453: a function on the strip `1/2 < Re < 3/2` of period `1/2` which grows less than `exp (2π |Im|)` is constant. -/

set_option autoImplicit false
open Set Filter Topology Complex

namespace CriticalFK.P453

/-- The open strip. -/
def strip : Set ℂ := {z | 1 / 2 < z.re ∧ z.re < 3 / 2}

theorem strip_open : IsOpen strip :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

theorem strip_preconnected : IsPreconnected strip :=
  ((convex_halfSpace_re_gt (1 / 2)).inter (convex_halfSpace_re_lt (3 / 2))).isPreconnected

theorem one_mem_strip : (1 : ℂ) ∈ strip := by constructor <;> norm_num

noncomputable def sn (z : ℂ) : ℂ := Complex.sin (2 * Real.pi * (z - 1))

theorem sn_diff : Differentiable ℂ sn := by unfold sn; fun_prop

theorem sn_shift (z : ℂ) : sn (z + 1 / 2) = -sn z := by
  unfold sn
  rw [show 2 * (Real.pi : ℂ) * (z + 1 / 2 - 1) = 2 * Real.pi * (z - 1) + Real.pi by ring, Complex.sin_add_pi]

theorem sn_ne {z : ℂ} (hz : z ∈ strip) (h1 : z ≠ 1) : sn z ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2 : z = 1 + k / 2 := by
    have : 2 * (Real.pi : ℂ) * (z - 1) = Real.pi * k := by rw [hk]; ring
    have := mul_left_cancel₀ hpi (by linear_combination this : (Real.pi : ℂ) * (2 * (z - 1)) = Real.pi * k)
    linear_combination this / 2
  have h3 : z.re = 1 + (k : ℝ) / 2 := by rw [h2]; simp
  have h4 : (-1 : ℝ) < k := by linarith [hz.1]
  have h5 : (k : ℝ) < 1 := by linarith [hz.2]
  have : k = 0 := by
    have : -1 < k := by exact_mod_cast h4
    have : k < 1 := by exact_mod_cast h5
    omega
  exact h1 (by rw [h2, this]; simp)

theorem norm_sin_ge (w : ℂ) : (Real.exp |w.im| - Real.exp (-|w.im|)) / 2 ≤ ‖Complex.sin w‖ := by
  have h : ‖Complex.sin w‖ = ‖Complex.exp (-w * I) - Complex.exp (w * I)‖ / 2 := by
    rw [Complex.sin, norm_div, norm_mul, norm_I, mul_one]; simp
  have a1 : ‖Complex.exp (-w * I)‖ = Real.exp w.im := by rw [Complex.norm_exp]; simp
  have a2 : ‖Complex.exp (w * I)‖ = Real.exp (-w.im) := by rw [Complex.norm_exp]; simp
  rw [h]
  have b1 := norm_sub_norm_le (Complex.exp (-w * I)) (Complex.exp (w * I))
  have b2 := norm_sub_norm_le (Complex.exp (w * I)) (Complex.exp (-w * I))
  rw [norm_sub_rev] at b2
  rw [a1, a2] at b1 b2
  rcases abs_cases w.im with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
  · linarith
  · rw [neg_neg]; linarith

theorem sn_ge {z : ℂ} (h : 1 ≤ |z.im|) : Real.exp (2 * Real.pi * |z.im|) / 4 ≤ ‖sn z‖ := by
  have hp := Real.pi_gt_three
  have e : (2 * (Real.pi : ℂ) * (z - 1)).im = 2 * Real.pi * z.im := by
    have : 2 * (Real.pi : ℂ) * (z - 1) = ((2 * Real.pi : ℝ) : ℂ) * (z - 1) := by push_cast; ring
    rw [this, Complex.im_ofReal_mul]; simp
  have := norm_sin_ge (2 * (Real.pi : ℂ) * (z - 1))
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at this
  refine le_trans ?_ this
  have h1 : 1 ≤ 2 * Real.pi * |z.im| := by nlinarith
  have h2 := Real.add_one_le_exp (2 * Real.pi * |z.im|)
  have h3 : Real.exp (-(2 * Real.pi * |z.im|)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  linarith

theorem strip_const {R : ℂ → ℂ} (hd : DifferentiableOn ℂ R strip)
    (hp : ∀ z : ℂ, 1 / 2 < z.re → z.re < 1 → R (z + 1 / 2) = R z) {C : ℝ}
    (hb : ∀ z ∈ strip, 1 ≤ |z.im| → ‖R z‖ ≤ C * Real.exp (Real.pi * |z.im|)) : ∀ z ∈ strip, R z = R 1 := by
  have hN : strip ∈ 𝓝 (1 : ℂ) := strip_open.mem_nhds one_mem_strip
  have hD0 : ∀ z ∈ strip, dslope sn 1 z ≠ 0 := by
    intro z hz
    by_cases h : z = 1
    · subst h
      rw [dslope_same]
      have h1 : HasDerivAt (fun z : ℂ => 2 * (Real.pi : ℂ) * (z - 1)) (2 * Real.pi) 1 := by
        simpa using ((hasDerivAt_id (1 : ℂ)).sub_const 1).const_mul (2 * (Real.pi : ℂ))
      have : HasDerivAt sn (Complex.cos (2 * Real.pi * ((1 : ℂ) - 1)) * (2 * Real.pi)) 1 := h1.csin
      rw [this.deriv]; simp [Real.pi_ne_zero]
    · rw [dslope_of_ne _ h, slope_def_field]
      have : sn 1 = 0 := by simp [sn]
      rw [this, sub_zero]
      exact div_ne_zero (sn_ne hz h) (sub_ne_zero.2 h)
  let G : ℂ → ℂ := fun z => dslope R 1 z / dslope sn 1 z
  have hG : DifferentiableOn ℂ G strip :=
    ((differentiableOn_dslope hN).2 hd).div ((differentiableOn_dslope hN).2 sn_diff.differentiableOn) hD0
  have hGe : ∀ z, z ≠ 1 → G z = (R z - R 1) / sn z := by
    intro z hz
    have : sn 1 = 0 := by simp [sn]
    simp only [G, dslope_of_ne _ hz, slope_def_field, this, sub_zero]
    exact div_div_div_cancel_right₀ (sub_ne_zero.2 hz) _ _
  have hGp : ∀ z : ℂ, 1 / 2 < z.re → z.re < 1 → ‖G (z + 1 / 2)‖ = ‖G z‖ := by
    intro z h1 h2
    have a1 : z ≠ 1 := by rintro rfl; simp at h2
    have a2 : z + 1 / 2 ≠ 1 := fun h => by
      have := congrArg Complex.re h
      simp at this; linarith
    rw [hGe _ a1, hGe _ a2, hp z h1 h2, sn_shift, div_neg, norm_neg]
  have hdec : ∀ z ∈ strip, 1 ≤ |z.im| → ‖G z‖ ≤ 4 * (|C| + ‖R 1‖) * Real.exp (-(Real.pi * |z.im|)) := by
    intro z hz h
    have a1 : z ≠ 1 := by rintro rfl; norm_num at h
    have hq := sn_ge h
    have hs : 0 < Real.exp (2 * Real.pi * |z.im|) / 4 := by positivity
    rw [hGe _ a1, norm_div, div_le_iff₀ (hs.trans_le hq)]
    have h1 : 1 ≤ Real.exp (Real.pi * |z.im|) := Real.one_le_exp (by positivity)
    have h2 : ‖R z - R 1‖ ≤ (|C| + ‖R 1‖) * Real.exp (Real.pi * |z.im|) := by
      refine (norm_sub_le _ _).trans ?_
      have := hb z hz h
      have h3 := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos (Real.pi * |z.im|)).le
      nlinarith [norm_nonneg (R 1)]
    refine h2.trans ?_
    have h4 : Real.exp (-(Real.pi * |z.im|)) * Real.exp (2 * Real.pi * |z.im|) = Real.exp (Real.pi * |z.im|) := by
      rw [← Real.exp_add]; ring_nf
    calc (|C| + ‖R 1‖) * Real.exp (Real.pi * |z.im|)
        = 4 * (|C| + ‖R 1‖) * Real.exp (-(Real.pi * |z.im|)) * (Real.exp (2 * Real.pi * |z.im|) / 4) := by
          rw [← h4]; ring
      _ ≤ _ := by gcongr
  have hlim : ∀ ε > (0 : ℝ), ∃ Y ≥ (1 : ℝ), ∀ y ≥ Y, 4 * (|C| + ‖R 1‖) * Real.exp (-(Real.pi * y)) < ε := by
    intro ε hε
    have h1 : Tendsto (fun y : ℝ => 4 * (|C| + ‖R 1‖) * Real.exp (-(Real.pi * y))) atTop (𝓝 (4 * (|C| + ‖R 1‖) * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop Real.pi_pos)).const_mul _
    rw [mul_zero] at h1
    obtain ⟨Y, hY⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hε))
    exact ⟨max Y 1, le_max_right _ _, fun y hy => hY y ((le_max_left _ _).trans hy)⟩
  -- the values on the closed strip `[3/4, 5/4]` are all values
  have hred : ∀ z ∈ strip, ∃ z' : ℂ, 3 / 4 ≤ z'.re ∧ z'.re ≤ 5 / 4 ∧ ‖G z'‖ = ‖G z‖ := by
    intro z hz
    rcases lt_or_ge z.re (3 / 4) with h | h
    · exact ⟨z + 1 / 2, by simp; linarith [hz.1], by simp; linarith, hGp z hz.1 (by linarith)⟩
    rcases le_or_gt z.re (5 / 4) with h' | h'
    · exact ⟨z, h, h', rfl⟩
    · refine ⟨z - 1 / 2, by simp; linarith, by simp; linarith [hz.2], ?_⟩
      have := hGp (z - 1 / 2) (by simp; linarith) (by simp; linarith [hz.2])
      rw [sub_add_cancel] at this; exact this.symm
  have hsub : ∀ z : ℂ, 3 / 4 ≤ z.re → z.re ≤ 5 / 4 → z ∈ strip := fun z h1 h2 => ⟨by linarith, by linarith⟩
  have hzero : ∀ z ∈ strip, G z = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨z0, hz0, hne⟩ := hcon
    obtain ⟨z1, h1a, h1b, h1c⟩ := hred z0 hz0
    have hpos : 0 < ‖G z1‖ := by rw [h1c]; exact norm_pos_iff.2 hne
    obtain ⟨Y, hY1, hY⟩ := hlim _ hpos
    let K : Set ℂ := Icc (3 / 4) (5 / 4) ×ℂ Icc (-Y) Y
    have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
    have hout : ∀ z : ℂ, 3 / 4 ≤ z.re → z.re ≤ 5 / 4 → z ∉ K → ‖G z‖ < ‖G z1‖ := by
      intro z h1 h2 h3
      have h4 : Y < |z.im| := by
        by_contra h; exact h3 ⟨⟨h1, h2⟩, abs_le.1 (not_lt.1 h)⟩
      exact (hdec z (hsub z h1 h2) (hY1.le.trans h4.le)).trans_lt (hY _ h4.le)
    have hz1 : z1 ∈ K := by by_contra h; exact lt_irrefl _ (hout z1 h1a h1b h)
    obtain ⟨z2, hz2, hmax⟩ := hK.exists_isMaxOn ⟨z1, hz1⟩
      ((hG.continuousOn.mono fun z hz => hsub z hz.1.1 hz.1.2).norm)
    have hz2s : z2 ∈ strip := hsub z2 hz2.1.1 hz2.1.2
    have hall : IsMaxOn (norm ∘ G) strip z2 := by
      intro z hz
      obtain ⟨z', a, b, c⟩ := hred z hz
      show ‖G z‖ ≤ ‖G z2‖
      rw [← c]
      by_cases hk : z' ∈ K
      · exact hmax hk
      · exact (hout z' a b hk).le.trans (hmax hz1)
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm strip_preconnected strip_open hG hz2s hall
    have hY' : |(1 + (Y : ℂ) * I).im| = Y := by simp; linarith
    have hm : (1 + (Y : ℂ) * I) ∈ strip := by constructor <;> simp <;> norm_num
    have e := hconst hm
    have h5 := (hdec _ hm (by rw [hY']; exact hY1)).trans_lt (hY _ (by rw [hY']))
    rw [show G (1 + (Y : ℂ) * I) = G z2 from e] at h5
    exact absurd (hmax hz1) (not_le.2 h5)
  intro z hz
  by_cases h : z = 1
  · rw [h]
  · have := hzero z hz
    rw [hGe z h, div_eq_zero_iff] at this
    exact sub_eq_zero.1 (this.resolve_right (sn_ne hz h))

end CriticalFK.P453
