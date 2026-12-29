import CriticalFK.P144Model

/-! Two occurrences with the same position in the model are equal or folded together;
the named arcs are covered by labels. -/

noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Classical CriticalFK.P144
namespace CriticalFK.P144
open S07 Lam

variable {v : CornerPath} {R : ℕ → ℝ} (hv : CornerRegular v) (h : RadiusBounds v R)

include hv in
theorem one_le_before (a : Side) (t : ℝ≥0) : 1 ≤ contourBefore v a t := by
  rw [P142.contourBefore_eq]
  have := P142.one_add_le_B (s := P142.ST v) (P142.Wc_nonneg (v := v) (a := a)) t
  linarith [t.coe_nonneg]

/-- A rim label lies strictly inside its aperture. -/
theorem rim_inside {n : ℕ} {t : ℝ≥0} {a : Side} (hn : jumpEnumeration v n = some (t, a))
    {κ x : ℝ} (hκ : κ ∈ Ioo (-1 : ℝ) 1)
    (hx : x = contourBefore v a t + jumpDuration n * ((1 + κ) / 2)) :
    contourBefore v a t < x ∧ x < contourAfter v a t ∧ contourTime v a x = t := by
  have hd := duration_pos n
  have h1 : contourBefore v a t < x := by rw [hx]; nlinarith [hκ.1]
  have h2 : x < contourAfter v a t := by rw [hx, after_some hn]; nlinarith [hκ.2]
  exact ⟨h1, h2, clock_unique h1.le h2.le⟩

include hv in
theorem jump_time {n : ℕ} {t : ℝ≥0} {a : Side} (hn : jumpEnumeration v n = some (t, a)) :
    0 < t ∧ (t : ℝ≥0∞) < v.1 := by
  have := (P142.isJumpEnumeration.2 v).1 (t, a) |>.mpr ⟨n, hn⟩
  exact ⟨this.1, this.2.1⟩

theorem rim_not_tip {u : Occurrence v} (hu : RimPos hv h u) (t : ℝ≥0) : ¬ IsTipCopy v t u := by
  obtain ⟨n, s, κ, hn, hκ, hx, _⟩ := hu
  obtain ⟨h1, h2, h3⟩ := rim_inside hn hκ hx
  intro ht
  have := (tipLabel_of_tip ht).2
  rw [h3] at this
  subst this
  rcases ht.2 with e | e <;> linarith

theorem rim_not_target {u : Occurrence v} (hu : RimPos hv h u) : ¬ IsTargetCopy v u := by
  obtain ⟨n, s, κ, hn, hκ, hx, _⟩ := hu
  obtain ⟨h1, h2, h3⟩ := rim_inside hn hκ hx
  have hb := one_le_before hv u.val.1 s
  rintro (ht | ht)
  · linarith
  · have := (clock_eq_life_iff hv ⟨by linarith, u.2.2⟩).mpr ht
    rw [h3] at this
    have h4 := (P142.lt_life hv).mp (jump_time hv hn).2
    exact h4.ne this

theorem tip_place {u : Occurrence v} {t : ℝ≥0} (ht : IsTipCopy v t u) :
    plc hv h u = diameterPoint v t := by
  have hpos := tip_height_pos hv ht
  rcases occ_cases hv h u with hu | ⟨s, hs, hu⟩ | ⟨hu, _⟩ | hu
  · linarith [target_height hv hu.1]
  · rw [hu, ← (tipLabel_of_tip hs).2, (tipLabel_of_tip ht).2]
  · have := (tipLabels_iff.mp (tipLabel_of_tip ht).1).1
    linarith [hu.2]
  · exact absurd ht (rim_not_tip hv h hu t)

theorem target_place {u : Occurrence v} (ht : IsTargetCopy v u) : plc hv h u = 1 := by
  have hz := target_height hv ht
  rcases occ_cases hv h u with hu | ⟨s, hs, hu⟩ | ⟨hu, _⟩ | hu
  · exact hu.2
  · linarith [tip_height_pos hv hs]
  · rcases ht with e | e
    · linarith [hu.1]
    · linarith [hu.2, one_lt_end' hv h u.val.1]
  · exact absurd ht (rim_not_target hv h hu)

theorem root_pos {κ : ℝ} (hκ : κ ∈ Ioo (-1 : ℝ) 1) :
    0 < √(1 - κ ^ 2) ∧ √(1 - κ ^ 2) ^ 2 = 1 - κ ^ 2 := by
  have : 0 < 1 - κ ^ 2 := by nlinarith [hκ.1, hκ.2]
  exact ⟨Real.sqrt_pos.mpr this, Real.sq_sqrt this.le⟩

theorem rim_im {n : ℕ} {κ : ℝ} (hκ : κ ∈ Ioo (-1 : ℝ) 1) :
    (rim v R n κ).im = R n * (1 - κ ^ 2) := by
  have := (root_pos hκ).2
  simp only [rim, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add]
  rw [mul_assoc, ← pow_two, this]

theorem rim_re {n : ℕ} {κ : ℝ} :
    (rim v R n κ).re = pos v n + R n * √(1 - κ ^ 2) * κ := by
  simp only [rim, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]

theorem rim_im_pos {n : ℕ} {j : ℝ≥0 × Side} (h : RadiusBounds v R)
    (hn : jumpEnumeration v n = some j) {κ : ℝ} (hκ : κ ∈ Ioo (-1 : ℝ) 1) :
    0 < (rim v R n κ).im := by
  rw [rim_im hκ]
  have := (h n j hn).1
  have : 0 < 1 - κ ^ 2 := by nlinarith [hκ.1, hκ.2]
  positivity

theorem rim_mem {n : ℕ} {j : ℝ≥0 × Side} (hn : jumpEnumeration v n = some j) {κ : ℝ}
    (hκ : κ ∈ Ioo (-1 : ℝ) 1) : flp j.2 (rim v R n κ) ∈ tangentDisk v (model hv h) n := by
  rw [mem_disk hv h hn, flp_flp, rim_im hκ]
  have e1 := Complex.sq_norm (rim v R n κ - pos v n)
  rw [Complex.normSq_apply] at e1
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
    rim_re, rim_im hκ] at e1
  have hs := (root_pos hκ).2
  have : ‖rim v R n κ - pos v n‖ ^ 2 = R n * (R n * (1 - κ ^ 2)) := by
    rw [e1]
    linear_combination (R n ^ 2 * κ ^ 2) * hs
  rw [this]

theorem arc_im {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < (Complex.exp ((Real.pi * x : ℝ) * Complex.I)).im := by
  rw [Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])

theorem side_of_flp {a b : Side} {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (he : flp a z = flp b w) : a = b ∧ z = w := by
  by_cases hab : a = b
  · subst hab; exact ⟨rfl, flp_inj a he⟩
  · have := congrArg Complex.im he
    rw [flp_im, flp_im, sg_other hab] at this
    cases b <;> simp only [sg] at this <;> linarith

theorem flp_im_ne {a : Side} {z : ℂ} (hz : 0 < z.im) : (flp a z).im ≠ 0 := by
  rw [flp_im]; cases a <;> simp [sg, hz.ne']

/-- Equal positions only come from the folds. -/
theorem place_eq {u w : Occurrence v} (he : plc hv h u = plc hv h w) : u = w ∨ Fold v u w := by
  have real_case : ∀ u w : Occurrence v, plc hv h u = plc hv h w →
      (TargetPos hv h u ∨ TipPos hv h u) → u = w ∨ Fold v u w := by
    intro u w he hu
    have hreal : (plc hv h u).im = 0 := by
      rcases hu with hu | ⟨t, _, hu⟩
      · rw [hu.2]; simp
      · rw [hu, diam_real]
    rcases occ_cases hv h w with hw | ⟨s, hs, hw⟩ | ⟨hw1, hw⟩ | ⟨n, t, κ, hn, hκ, _, hw⟩
    · rcases hu with hu | ⟨t, ht, hu⟩
      · exact .inr (.inr ⟨hu.1, hw.1⟩)
      · rw [hu, hw.2, ← diam_life hv] at he
        have := diameter_injective hv he
        exact absurd ((P142.lt_life hv).mp ht.1) (by rw [this]; exact lt_irrefl _)
    · rcases hu with hu | ⟨t, ht, hu⟩
      · rw [hu.2, hw, ← diam_life hv] at he
        have := diameter_injective hv he
        exact absurd ((P142.lt_life hv).mp hs.1) (by rw [← this]; exact lt_irrefl _)
      · rw [hu, hw] at he
        have := diameter_injective hv he
        subst this
        exact .inr (.inl ⟨t, ht, hs⟩)
    · rw [he, hw] at hreal
      exact absurd hreal (flp_im_ne (arc_im hw1))
    · rw [he, hw] at hreal
      exact absurd hreal (flp_im_ne (rim_im_pos h hn hκ))
  have cu := occ_cases hv h u
  have cw := occ_cases hv h w
  by_cases r1 : TargetPos hv h u ∨ TipPos hv h u
  · exact real_case u w he r1
  by_cases r2 : TargetPos hv h w ∨ TipPos hv h w
  · rcases real_case w u he.symm r2 with e | e
    · exact .inl e.symm
    · exact .inr (fold_symm e)
  left
  have cu' : ArcPos hv h u ∨ RimPos hv h u := by tauto
  have cw' : ArcPos hv h w ∨ RimPos hv h w := by tauto
  have norm_rim : ∀ u, RimPos hv h u → ‖plc hv h u‖ < 1 := by
    rintro u ⟨n, t, κ, hn, hκ, _, hu⟩
    have := ((model_tangent hv h).1 n _ hn).2.1 (rim_mem hv h hn hκ)
    rw [hu]; simpa using this
  have norm_arc : ∀ u, ArcPos hv h u → ‖plc hv h u‖ = 1 := by
    rintro u ⟨_, hu⟩
    rw [hu, norm_flp]; exact Complex.norm_exp_ofReal_mul_I _
  rcases cu' with hu | hu <;> rcases cw' with hw | hw
  · obtain ⟨ha, hz⟩ := side_of_flp (arc_im hu.1) (arc_im hw.1)
      (hu.2.symm.trans (he.trans hw.2))
    have hre := congrArg Complex.re hz
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at hre
    have hpi := Real.pi_pos
    have := Real.injOn_cos ⟨mul_nonneg hpi.le hu.1.1.le, by nlinarith [hu.1.2]⟩
      ⟨mul_nonneg hpi.le hw.1.1.le, by nlinarith [hw.1.2]⟩ hre
    exact Subtype.ext (Prod.ext ha (mul_left_cancel₀ hpi.ne' this))
  · have := norm_arc u hu
    rw [he] at this
    linarith [norm_rim w hw]
  · have := norm_arc w hw
    rw [← he] at this
    linarith [norm_rim u hu]
  · obtain ⟨n, t, κ, hn, hκ, hx, hup⟩ := hu
    obtain ⟨m, s, κ', hm, hκ', hx', hwp⟩ := hw
    have e := hup.symm.trans (he.trans hwp)
    have hnm : n = m := by
      by_contra hne
      have h1 := rim_mem hv h hn hκ
      have h2 := rim_mem hv h hm hκ'
      dsimp only at h1 h2
      rw [e] at h1
      exact disjoint_left.mp ((model_tangent hv h).2.1 n m hne) h1 h2
    subst hnm
    have hts := Option.some.inj (hn.symm.trans hm)
    have ht : t = s := congrArg Prod.fst hts
    obtain ⟨ha, hz⟩ := side_of_flp (rim_im_pos h hn hκ) (rim_im_pos h hm hκ') e
    have hr := (h n _ hn).1
    have i1 := congrArg Complex.im hz
    have i2 := congrArg Complex.re hz
    rw [rim_im hκ, rim_im hκ'] at i1
    rw [rim_re, rim_re] at i2
    have i3 := mul_left_cancel₀ hr.ne' i1
    rw [← i3] at i2
    have hs := (root_pos hκ).1
    have hk : κ = κ' := mul_left_cancel₀ (mul_pos hr hs).ne' (add_left_cancel i2)
    refine Subtype.ext (Prod.ext ha ?_)
    rw [hx, hx', hk, ht, ha]

end CriticalFK.P144
