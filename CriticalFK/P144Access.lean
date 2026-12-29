import CriticalFK.P144Labels

/-! The prime-side access statement, and which points of the sphere the two charts and
the labels cover. -/

noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Classical CriticalFK.P144
namespace CriticalFK.P144
open S07 Lam

variable {v : CornerPath} {R : ℕ → ℝ} (hv : CornerRegular v) (h : RadiusBounds v R)

include hv in
theorem after_lt_end {a : Side} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1) :
    contourAfter v a t < contourEnd v a := by
  have hl := (P142.lt_life hv).mp ht
  have h1 := P142.A_add_le_B (s := P142.ST v) (P142.Wc_nonneg (v := v) (a := a))
    P142.Wc_summable hl
  rw [← P142.contourAfter_eq, ← P142.contourBefore_eq, before_life hv] at h1
  have : (t : ℝ) < v.1.toNNReal := hl
  linarith

/-- The two occurrences of a real time on one side. -/
def bef (hv : CornerRegular v) (a : Side) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1) : Occurrence v :=
  ⟨(a, contourBefore v a t), by linarith [one_le_before hv a t],
    ((before_le_after t).trans (after_lt_end hv ht).le)⟩

def aft (hv : CornerRegular v) (a : Side) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1) : Occurrence v :=
  ⟨(a, contourAfter v a t), by linarith [one_le_before hv a t, before_le_after (v := v) (a := a) t],
    (after_lt_end hv ht).le⟩

theorem bef_tip {a : Side} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1) : IsTipCopy v t (bef hv a ht) :=
  ⟨ht, .inl rfl⟩
theorem aft_tip {a : Side} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1) : IsTipCopy v t (aft hv a ht) :=
  ⟨ht, .inr rfl⟩

/-- A last label, a target copy. -/
def lst (hv : CornerRegular v) (h : RadiusBounds v R) (a : Side) : Occurrence v :=
  ⟨(a, contourEnd v a), by linarith [one_lt_end' hv h a], le_rfl⟩

theorem cover_diam {t : ℝ≥0} (ht : t ≤ v.1.toNNReal) (a : Side) :
    ∃ u : Occurrence v, (IsTipCopy v t u ∨ (t = v.1.toNNReal ∧ IsTargetCopy v u)) ∧
      plc hv h u = diameterPoint v t := by
  rcases ht.eq_or_lt with e | e
  · refine ⟨lst hv h a, .inr ⟨e, .inr rfl⟩, ?_⟩
    rw [target_place hv h (.inr rfl), e, diam_life hv]
  · have ht' := (P142.lt_life hv).mpr e
    exact ⟨bef hv a ht', .inl (bef_tip hv ht'), tip_place hv h (bef_tip hv ht')⟩

theorem cover_arc {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ u : Occurrence v, u.val.2 ≤ 1 ∧ plc hv h u = z := by
  have hpi := Real.pi_pos
  have key : ∀ a, 0 ≤ (flp a z).im → ∃ u : Occurrence v, u.val.2 ≤ 1 ∧ plc hv h u = z := by
    intro a hi
    set w := flp a z with hw
    have hnw : ‖w‖ = 1 := by rw [hw, norm_flp, hz]
    have h0 : 0 ≤ w.arg / Real.pi := div_nonneg (Complex.arg_nonneg_iff.mpr hi) hpi.le
    have h1 : w.arg / Real.pi ≤ 1 := by rw [div_le_one hpi]; exact Complex.arg_le_pi w
    refine ⟨⟨(a, w.arg / Real.pi), h0, h1.trans (one_lt_end' hv h a).le⟩, h1, ?_⟩
    have := (chart_spec hv h a).2.2.2.2.1 _ ⟨h0, h1⟩
    rw [comb_L] at this
    show flp a (chart hv h a (pt (contourEnd v a) (w.arg / Real.pi))) = z
    rw [this, mul_div_cancel₀ _ hpi.ne']
    have h2 := Complex.norm_mul_exp_arg_mul_I w
    rw [hnw, Complex.ofReal_one, one_mul] at h2
    rw [h2, hw, flp_flp]
  rcases le_total 0 z.im with hi | hi
  · exact key .left (by simpa [flp] using hi)
  · exact key .right (by simpa [flp] using hi)

/-- A label strictly inside an aperture has the expected position. -/
theorem rim_place {n : ℕ} {t : ℝ≥0} {κ : ℝ} {u : Occurrence v}
    (hn : jumpEnumeration v n = some (t, u.val.1)) (hκ : κ ∈ Ioo (-1 : ℝ) 1)
    (hx : u.val.2 = contourBefore v u.val.1 t + jumpDuration n * ((1 + κ) / 2)) :
    plc hv h u = flp u.val.1 (rim v R n κ) := by
  obtain ⟨h1, h2, h3⟩ := rim_inside hn hκ hx
  have hb := one_le_before hv u.val.1 t
  have ht := (jump_time hv hn).2
  rcases occ_cases hv h u with hu | ⟨s, hs, hu⟩ | ⟨hu, _⟩ | ⟨m, s, κ', hm, hκ', hx', hu⟩
  · rcases hu.1 with e | e
    · linarith
    · linarith [after_lt_end hv (a := u.val.1) ht]
  · have := (tipLabel_of_tip hs).2
    rw [h3] at this
    subst this
    rcases hs.2 with e | e <;> linarith
  · linarith [hu.2]
  · have h4 := (rim_inside hm hκ' hx').2.2
    rw [h3] at h4
    subst h4
    have hmn := (P142.isJumpEnumeration.2 v).2 n m _ hn hm
    subst hmn
    have : κ = κ' := by
      rw [hx] at hx'
      have := mul_left_cancel₀ (duration_pos n).ne' (add_left_cancel hx')
      linarith
    rw [this]; exact hu

theorem mem_rim {n : ℕ} {j : ℝ≥0 × Side} (hj : jumpEnumeration v n = some j) {z : ℂ}
    (hz : z ∈ frontier (tangentDisk v (model hv h) n)) :
    ‖flp j.2 z - pos v n‖ ^ 2 = R n * (flp j.2 z).im := by
  have hr := (h n j hj).1
  have hcl : IsClosed (tangentDisk v (model hv h) n) := by
    unfold tangentDisk; split_ifs
    · exact isClosed_closedBall
    · exact isClosed_empty
  have h1 := (mem_disk hv h hj z).mp (hcl.frontier_subset hz)
  refine le_antisymm h1 (not_lt.mp fun hlt => hz.2 ?_)
  rw [mem_interior_iff_mem_nhds]
  have hO : IsOpen {w : ℂ | ‖flp j.2 w - pos v n‖ ^ 2 < R n * (flp j.2 w).im} :=
    isOpen_lt (((flp_continuous _).sub continuous_const).norm.pow 2)
      (continuous_const.mul (Complex.continuous_im.comp (flp_continuous _)))
  filter_upwards [hO.mem_nhds hlt] with w hw
  exact (mem_disk hv h hj w).mpr (le_of_lt hw)

theorem cover_rim {n : ℕ} {j : ℝ≥0 × Side} (hj : jumpEnumeration v n = some j) {z : ℂ}
    (hz : z ∈ frontier (tangentDisk v (model hv h) n)) :
    ∃ u : Occurrence v, u.val.1 = j.2 ∧ plc hv h u = z ∧
      (IsTipCopy v j.1 u ∨ ∃ κ ∈ Ioo (-1 : ℝ) 1,
        u.val.2 = contourBefore v j.2 j.1 + jumpDuration n * ((1 + κ) / 2)) := by
  obtain ⟨t, a⟩ := j
  have hr := (h n _ hj).1
  have ht := (jump_time hv hj).2
  have he := mem_rim hv h hj hz
  dsimp only at he ⊢
  set w := flp a z with hw
  have hzw : z = flp a w := by rw [hw, flp_flp]
  have e1 := Complex.sq_norm (w - pos v n)
  rw [Complex.normSq_apply] at e1
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at e1
  rcases (norm_nonneg (w - pos v n)).eq_or_lt with h0 | h0
  · refine ⟨bef hv a ht, rfl, ?_, .inl (bef_tip hv ht)⟩
    have hwp : w = pos v n := sub_eq_zero.mp (norm_eq_zero.mp h0.symm)
    rw [tip_place hv h (bef_tip hv ht), hzw, hwp, flp_ofReal, pos_eq hj]
    simp [diameterPoint]
  · set ρ := ‖w - pos v n‖
    have hi : 0 < w.im := by
      by_contra hc
      have : R n * w.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le (not_lt.mp hc)
      nlinarith
    let κ := (w.re - pos v n) / ρ
    have hκs : 1 - κ ^ 2 = (w.im / ρ) ^ 2 := by
      simp only [κ]; field_simp; linarith
    have hs : 0 < w.im / ρ := div_pos hi h0
    have hroot : √(1 - κ ^ 2) = w.im / ρ := by rw [hκs, Real.sqrt_sq hs.le]
    have hκ : κ ∈ Ioo (-1 : ℝ) 1 := by
      have : κ ^ 2 < 1 := by nlinarith [sq_pos_of_pos hs]
      exact abs_lt.mp ((sq_lt_one_iff_abs_lt_one κ).mp this)
    have hd := duration_pos n
    have hin := rim_inside (x := contourBefore v a t + jumpDuration n * ((1 + κ) / 2)) hj hκ rfl
    let u : Occurrence v := ⟨(a, contourBefore v a t + jumpDuration n * ((1 + κ) / 2)),
      by linarith [one_le_before hv a t, hin.1], by linarith [hin.2.1, after_lt_end hv (a := a) ht]⟩
    refine ⟨u, rfl, ?_, .inr ⟨κ, hκ, rfl⟩⟩
    rw [rim_place hv h (u := u) hj hκ rfl]
    show flp a (rim v R n κ) = z
    have hρ : R n * √(1 - κ ^ 2) = ρ := by
      rw [hroot, mul_div_assoc', ← he, pow_two, mul_div_assoc, div_self h0.ne', mul_one]
    have : rim v R n κ = w := by
      unfold rim
      rw [hρ, hroot]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, κ]
        field_simp; ring
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul]
        field_simp; ring
    rw [this, hw, flp_flp]

theorem region_image (a : Side) :
    sideRegion v (model hv h) a = flp a '' (comb hv h a).Reg := by
  ext z
  rw [region_iff hv h]
  exact ⟨fun hz => ⟨_, hz, flp_flp a z⟩, by rintro ⟨w, hw, rfl⟩; rwa [flp_flp]⟩

theorem side_circle (a : Side) :
    (model hv h).sideMap a '' sphere (0 : ℂ) 1 =
      OnePoint.some '' frontier (sideRegion v (model hv h) a) := by
  rw [region_image hv h, show flp a = flpH a from rfl, ← (flpH a).image_frontier,
    ← (chart_spec hv h a).2.2.1, ← image_comp, ← image_comp]
  rfl

theorem side_homeo (a : Side) :
    ∃ e : ball (0 : ℂ) 1 ≃ₜ sideRegion v (model hv h) a,
      ∀ z, (model hv h).sideMap a z.val = OnePoint.some (e z).val := by
  obtain ⟨e, he⟩ := (chart_spec hv h a).2.1
  let g : sideRegion v (model hv h) a ≃ₜ (comb hv h a).Reg :=
    (flpH a).subtype (fun z => region_iff hv h a z)
  refine ⟨e.trans g.symm, fun z => ?_⟩
  show OnePoint.some (flp a (chart hv h a z.val)) = _
  rw [he]
  rfl

/-- Circle points with a given tip position. -/
theorem tip_set {a : Side} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1) :
    {z : ℂ | ‖z‖ = 1 ∧ (model hv h).sideMap a z = OnePoint.some (diameterPoint v t)} =
      {pt (contourEnd v a) (contourBefore v a t), pt (contourEnd v a) (contourAfter v a t)} := by
  have hL : 0 < contourEnd v a := by linarith [one_lt_end' hv h a]
  ext z
  constructor
  · rintro ⟨hz, he⟩
    obtain ⟨x, hx, rfl⟩ := pt_surj hL hz
    let u : Occurrence v := ⟨(a, x), hx⟩
    have hu : plc hv h u = plc hv h (bef hv a ht) := by
      rw [tip_place hv h (bef_tip hv ht)]
      exact OnePoint.coe_injective he
    have : IsTipCopy v t u := by
      rcases place_eq hv h hu with e | ⟨s, hs, hs'⟩ | ⟨_, hs'⟩
      · rw [e]; exact bef_tip hv ht
      · have := (tipLabel_of_tip hs').2.symm.trans (tipLabel_of_tip (bef_tip hv ht)).2
        rwa [this] at hs
      · linarith [target_height hv hs', tip_height_pos hv (bef_tip (a := a) hv ht)]
    rcases this.2 with e | e
    · left; rw [show x = contourBefore v a t from e]
    · right; rw [show x = contourAfter v a t from e]; rfl
  · rintro (rfl | rfl)
    · exact ⟨norm_pt _, congrArg OnePoint.some (tip_place hv h (bef_tip (a := a) hv ht))⟩
    · exact ⟨norm_pt _, congrArg OnePoint.some (tip_place hv h (aft_tip (a := a) hv ht))⟩

theorem access : PrimeSideAccess v (model hv h) := by
  intro a
  refine ⟨side_homeo hv h a, side_circle hv h a, fun t _ ht => ?_⟩
  have hL : 0 < contourEnd v a := by linarith [one_lt_end' hv h a]
  rw [tip_set hv h ht]
  split_ifs with hj
  · obtain ⟨n, hn⟩ := hj
    apply encard_pair
    intro he
    have hd := duration_pos n
    have ha := after_some hn
    have h1 := one_le_before hv a t
    have h2 := after_lt_end hv (a := a) ht
    rcases pt_eq hL ⟨by linarith, by linarith⟩ ⟨by linarith, h2.le⟩ he with e | e | e
    · linarith
    · linarith [e.1]
    · linarith [e.1]
  · push Not at hj
    rw [after_none hj]; simp

theorem side_continuous (a : Side) :
    ContinuousOn ((model hv h).sideMap a) (closedBall 0 1) :=
  OnePoint.continuous_coe.comp_continuousOn
    ((flp_continuous a).comp_continuousOn (chart_spec hv h a).1)

theorem chart_im_nonneg (a : Side) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    0 ≤ (chart hv h a z).im := by
  have h1 : chart hv h a z ∈ frontier (comb hv h a).Reg :=
    (chart_spec hv h a).2.2.1 ▸ mem_image_of_mem _ hz
  have h2 : closure (comb hv h a).Reg ⊆ {w | 0 ≤ w.im} :=
    closure_minimal (fun w hw => le_of_lt hw.2.1) (isClosed_le continuous_const Complex.continuous_im)
  exact h2 (frontier_subset_closure h1)

/-- An interior chart point has no other preimage on either side. -/
theorem inner_unique {a b : Side} {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ ≤ 1)
    (he : (model hv h).sideMap a z = (model hv h).sideMap b w) : a = b ∧ z = w := by
  have he' : flp a (chart hv h a z) = flp b (chart hv h b w) := OnePoint.coe_injective he
  obtain ⟨ea, hea⟩ := (chart_spec hv h a).2.1
  have hzR : chart hv h a z ∈ (comb hv h a).Reg := by
    rw [hea ⟨z, by simpa using hz⟩]; exact (ea _).2
  rcases hw.eq_or_lt with hw1 | hw1
  · have hws : w ∈ sphere (0 : ℂ) 1 := by simpa using hw1
    by_cases hab : a = b
    · subst hab
      exact absurd (flp_inj a he' ▸ hzR) ((chart_spec hv h a).2.2.2.1 w hws)
    · have h1 := congrArg Complex.im he'
      rw [flp_im, flp_im, sg_other hab] at h1
      have h2 := chart_im_nonneg hv h b hws
      have h3 : 0 < (chart hv h a z).im := hzR.2.1
      cases b <;> simp only [sg] at h1 <;> linarith
  · obtain ⟨eb, heb⟩ := (chart_spec hv h b).2.1
    have hwR : chart hv h b w ∈ (comb hv h b).Reg := by
      rw [heb ⟨w, by simpa using hw1⟩]; exact (eb _).2
    obtain ⟨hab, hc⟩ := side_of_flp hzR.2.1 hwR.2.1 he'
    subst hab
    refine ⟨rfl, ?_⟩
    rw [hea ⟨z, by simpa using hz⟩, hea ⟨w, by simpa using hw1⟩] at hc
    exact congrArg Subtype.val (ea.injective (Subtype.ext hc))

/-- Points outside both chart images lie on the skeleton. -/
theorem covered (x : AuxiliarySphere) :
    (∃ a, ∃ z : ℂ, ‖z‖ ≤ 1 ∧ (model hv h).sideMap a z = x) ∨
      x ∈ auxiliarySkeleton v (model hv h) := by
  induction x using OnePoint.rec with
  | infty => exact .inr (.inl rfl)
  | coe z =>
    by_cases h1 : ‖z‖ < 1
    · by_cases h2 : ∃ n, z ∈ tangentDisk v (model hv h) n
      · exact .inr (.inr ⟨z, .inr (mem_iUnion.mpr h2), rfl⟩)
      · push Not at h2
        have side : ∀ a, z ∈ sideRegion v (model hv h) a →
            ∃ a, ∃ z' : ℂ, ‖z'‖ ≤ 1 ∧ (model hv h).sideMap a z' = OnePoint.some z := by
          intro a ha
          obtain ⟨e, he⟩ := side_homeo hv h a
          refine ⟨a, (e.symm ⟨z, ha⟩).val, ?_, ?_⟩
          · have := (e.symm ⟨z, ha⟩).2
            exact (mem_ball_zero_iff.mp this).le
          · rw [he, e.apply_symm_apply]
        rcases lt_trichotomy z.im 0 with hi | hi | hi
        · exact .inl (side .right ⟨h1, by simpa using hi, h2⟩)
        · right; right
          refine ⟨z, .inl (.inr ?_), rfl⟩
          have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hi)
          obtain ⟨t, ht, ht'⟩ := diam_surj hv (x := z.re)
            (abs_le.mp ((Complex.abs_re_le_norm z).trans h1.le))
          exact ⟨t, ⟨bot_le, ht⟩, by rw [ht', ← hzr]⟩
        · exact .inl (side .left ⟨h1, by simpa using hi, h2⟩)
    · exact .inr (.inr ⟨z, .inl (.inl (by simpa using h1)), rfl⟩)

theorem place_skeleton (u : Occurrence v) :
    (model hv h).occurrence u ∈ auxiliarySkeleton v (model hv h) := by
  refine .inr ⟨plc hv h u, ?_, rfl⟩
  rcases occ_cases hv h u with hu | ⟨t, ht, hu⟩ | ⟨_, hu⟩ | ⟨n, t, κ, hn, hκ, _, hu⟩
  · left; left; rw [hu.2]; simp
  · left; right; rw [hu]
    exact ⟨t, ⟨bot_le, ((P142.lt_life hv).mp ht.1).le⟩, rfl⟩
  · left; left
    rw [hu, mem_compl_iff, mem_ball_zero_iff, norm_flp, Complex.norm_exp_ofReal_mul_I]
    exact lt_irrefl _
  · right
    rw [hu]
    exact mem_iUnion.mpr ⟨n, rim_mem hv h hn hκ⟩

end CriticalFK.P144
