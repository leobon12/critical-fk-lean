import CriticalFK.P1047Circle
import CriticalFK.P1007Charts
import CriticalFK.P114Arc

/-! P1055, part 5: the length of the circle of the marked disk is the image of the length of the line; arcs from the root. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1055
open S49 S41 S04

/-- The point of the circle which belongs to the real point `r`. -/
def uu (w : ℂ) (r : ℝ) : ℂ := P1007.diskCoord w r

theorem uu_def (w : ℂ) (r : ℝ) : uu w r = star w / w * ((r - w) / (r - star w)) := rfl

theorem uu_zero {w : ℂ} (hw : w ∈ H) : uu w 0 = 1 := by
  have h := P603.w_ne hw
  have h' := star_ne_zero.2 h
  rw [uu_def, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero h (by simpa using h))]
  push_cast; ring

theorem star_parts (w : ℂ) : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I ∧ star w = (w.re : ℂ) - (w.im : ℂ) * Complex.I :=
  ⟨(Complex.re_add_im w).symm, by apply Complex.ext <;> simp⟩

theorem uu_cayley {w : ℂ} (hw : w ∈ H) {r : ℝ} (hr : r ≠ 0) :
    uu w r = S04.cayley ((w.re / w.im - (w.re ^ 2 + w.im ^ 2) / (w.im * r) : ℝ) : ℂ) := by
  have hb : (w.im : ℂ) ≠ 0 := by have : (0 : ℝ) < w.im := hw; exact_mod_cast this.ne'
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  obtain ⟨h1, h2⟩ := star_parts w
  have hI := Complex.I_mul_I
  rw [uu_def, div_mul_div_comm, S04.cayley]
  refine Eq.trans ?_ (mul_div_mul_right _ _ (mul_ne_zero hb hr'))
  push_cast
  congr 1
  · rw [sub_mul, sub_mul, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hb, div_mul_cancel₀ _ (mul_ne_zero hb hr'), h2]
    linear_combination (-((w.re : ℂ) - (w.im : ℂ) * Complex.I)) * h1 + ((w.im : ℂ) * (w.im : ℂ)) * hI
  · rw [add_mul, sub_mul, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hb, div_mul_cancel₀ _ (mul_ne_zero hb hr'), h2]
    linear_combination ((r : ℂ) - ((w.re : ℂ) - (w.im : ℂ) * Complex.I)) * h1 + ((w.im : ℂ) * (w.im : ℂ)) * hI

theorem phase_cayley {w : ℂ} (hw : w ∈ H) : P612.rootPhase w = S04.cayley ((w.re / w.im : ℝ) : ℂ) := by
  have hb : (w.im : ℂ) ≠ 0 := by have : (0 : ℝ) < w.im := hw; exact_mod_cast this.ne'
  obtain ⟨h1, h2⟩ := star_parts w
  rw [P612.rootPhase, S04.cayley, h2]
  refine Eq.trans ?_ (mul_div_mul_right _ _ hb)
  push_cast
  rw [sub_mul, add_mul, div_mul_cancel₀ _ hb]
  congr 1
  · ring
  · nth_rw 1 [h1]; ring

theorem uu_pt {w : ℂ} (hw : w ∈ H) (r : ℝ) : P612.diskChart w hw (pt (r : ℂ)) = pt (uu w r) :=
  Lib.N34_5Fin.rmob_pt hw (P612.rootPhase_ne hw) (by simp)

theorem uu_norm {w : ℂ} (hw : w ∈ H) (r : ℝ) : ‖uu w r‖ = 1 := by
  by_cases h : r = 0
  · rw [h, uu_zero hw]; simp
  · rw [uu_cayley hw h]; exact P91.cayley_mem _

theorem measurable_uu (w : ℂ) : Measurable (uu w) := by
  unfold uu P1007.diskCoord Lib.N34_5FinDsk.mob
  fun_prop

/-- **The length of the circle.** -/
theorem circle_push {h : HField} (H0 : P468.CriticalBoundaryFull2 h) {w : ℂ} (hw : w ∈ H) :
    circleLen 2 (chg 2 pWin (rootH w) h) = (lenM 2 h).map (uu w) := by
  set g := P607.fromPoint (S04.cayley w) (P88.cayley_lt hw) with hg
  have hf : chg 2 pWin (rootH w) h = chg 2 pWin uncayley (P88.moved 2 g h) := by
    rw [← P601.centered_half h g, hg, P607.fromPoint_zero, P607.fromPoint_root,
      P607.centered_half 2 h hw]
  have hm : (circleLen 2 (chg 2 pWin (rootH w) h)).map (autMap g) = P468.criticalLM h := by
    rw [hf, P601.critical_circle_half (P468.critical_boundary_full_moved H0 g),
      P468.critical_LM_cov H0]
  have mk : Measurable fun z : ℂ => uu w (uncayley z).re :=
    (measurable_uu w).comp (Complex.measurable_re.comp (by unfold uncayley; fun_prop))
  have h1 : ∀ᵐ z ∂P468.criticalLM h, ∃ r : ℝ, S04.cayley r = z := by
    unfold P468.criticalLM
    have hc : MeasurableSet (range fun r : ℝ => S04.cayley r) := by
      rw [← image_univ]
      exact MeasurableSet.univ.image_of_measurable_injOn P88.measurable_circleMap fun a _ b _ hab => P91.cayley_inj hab
    exact (ae_map_iff P88.measurable_circleMap.aemeasurable hc).2 (Eventually.of_forall fun r => ⟨r, rfl⟩)
  rw [← hm] at h1
  have h2 := ae_of_ae_map (P88.measurable_autMap g).aemeasurable h1
  have h3 : ∀ᵐ u ∂circleLen 2 (chg 2 pWin (rootH w) h), uu w (uncayley (autMap g u)).re = u := by
    filter_upwards [h2, ae_iff.2 (P625.length_supported (chg 2 pWin (rootH w) h))] with u hu hc
    have hc' : ‖u‖ = 1 := by simpa [S04.boundaryCircle] using hc
    obtain ⟨r, hr⟩ := hu
    rw [← hr, P88.uncayley_cayley (by simp), Complex.ofReal_re]
    have h4 := P1047.root_real hw hc' hr.symm
    apply OnePoint.coe_injective
    change pt (uu w r) = pt u
    rw [← uu_pt hw, ← h4]
    exact (P612.diskChart w hw).apply_symm_apply _
  calc circleLen 2 (chg 2 pWin (rootH w) h) = (circleLen 2 (chg 2 pWin (rootH w) h)).map id := Measure.map_id.symm
    _ = (circleLen 2 (chg 2 pWin (rootH w) h)).map ((fun z : ℂ => uu w (uncayley z).re) ∘ autMap g) := Measure.map_congr (h3.mono fun u hu => hu.symm)
    _ = (P468.criticalLM h).map (fun z : ℂ => uu w (uncayley z).re) := by rw [← Measure.map_map mk (P88.measurable_autMap g), hm]
    _ = (lenM 2 h).map (uu w) := by
      unfold P468.criticalLM
      rw [Measure.map_map mk P88.measurable_circleMap]
      congr 1
      funext r
      show uu w (uncayley (S04.cayley r)).re = _
      rw [P88.uncayley_cayley (by simp), Complex.ofReal_re]

/-! ## Order on the circle, seen from 1 -/

theorem one_circle : ‖(1 : ℂ)‖ = 1 := by simp

theorem turn_cay {x y : ℝ} : turn 1 (S04.cayley x) < turn 1 (S04.cayley y) ↔ x < y := by
  have h := P114.turn_lt (t := 1) one_circle (x := x) (y := y)
  simpa only [P114.pp, one_mul] using h

theorem turn_cay_pos (x : ℝ) : 0 < turn 1 (S04.cayley x) :=
  (P104.turn_pos one_circle (P91.cayley_mem x) (P114.cayley_ne x)).1

theorem turn_one : turn 1 1 = 0 := P114.turn_self one_circle

theorem turn_uu_lt {w : ℂ} (hw : w ∈ H) {r y : ℝ} :
    turn 1 (uu w r) < turn 1 (S04.cayley y) ↔ r = 0 ∨ r ≠ 0 ∧ w.re / w.im - (w.re ^ 2 + w.im ^ 2) / (w.im * r) < y := by
  by_cases h : r = 0
  · rw [h, uu_zero hw, turn_one]; simp [turn_cay_pos]
  · rw [uu_cayley hw h, turn_cay]; simp [h]

theorem coef_pos {w : ℂ} (hw : w ∈ H) : 0 < (w.re ^ 2 + w.im ^ 2) / w.im := by
  have hb : (0 : ℝ) < w.im := hw
  positivity

/-- The points before the point `x > 0`. -/
theorem before_right {w : ℂ} (hw : w ∈ H) {x r : ℝ} (hx : 0 < x) : turn 1 (uu w r) < turn 1 (uu w x) ↔ r ∈ Ico 0 x := by
  have hc := coef_pos hw
  rw [uu_cayley hw hx.ne', turn_uu_lt hw, ← div_div, ← div_div]
  set c := (w.re ^ 2 + w.im ^ 2) / w.im
  constructor
  · rintro (rfl | ⟨h0, h⟩)
    · exact ⟨le_rfl, hx⟩
    · have h1 : c / x < c / r := by linarith
      have h2 : 0 < r := by
        by_contra hn
        have := div_nonpos_of_nonneg_of_nonpos hc.le (not_lt.1 hn)
        linarith [div_pos hc hx]
      exact ⟨h2.le, (div_lt_div_iff_of_pos_left hc hx h2).1 h1⟩
  · rintro ⟨h0, h⟩
    rcases h0.eq_or_lt with h0 | h0
    · exact Or.inl h0.symm
    · exact Or.inr ⟨h0.ne', by linarith [(div_lt_div_iff_of_pos_left hc hx h0).2 h]⟩

/-- The points before the infinite point. -/
theorem before_end {w : ℂ} (hw : w ∈ H) {r : ℝ} : turn 1 (uu w r) < turn 1 (P612.rootPhase w) ↔ 0 ≤ r := by
  have hc := coef_pos hw
  rw [phase_cayley hw, turn_uu_lt hw, ← div_div]
  set c := (w.re ^ 2 + w.im ^ 2) / w.im
  constructor
  · rintro (rfl | ⟨h0, h⟩)
    · exact le_rfl
    · by_contra hn
      have := div_nonpos_of_nonneg_of_nonpos hc.le (not_le.1 hn).le
      linarith
  · intro h0
    rcases h0.eq_or_lt with h0 | h0
    · exact Or.inl h0.symm
    · exact Or.inr ⟨h0.ne', by linarith [div_pos hc h0]⟩

/-- The points before the point `-x`. -/
theorem before_left {w : ℂ} (hw : w ∈ H) {x r : ℝ} (hx : 0 < x) : turn 1 (uu w r) < turn 1 (uu w (-x)) ↔ r ∉ Ico (-x) 0 := by
  have hc := coef_pos hw
  rw [uu_cayley hw (neg_ne_zero.2 hx.ne'), turn_uu_lt hw, ← div_div, ← div_div]
  set c := (w.re ^ 2 + w.im ^ 2) / w.im
  have hxn : c / -x = -(c / x) := div_neg _
  constructor
  · rintro (rfl | ⟨h0, h⟩) ⟨h1, h2⟩
    · exact lt_irrefl _ h2
    · have h3 : c / (-r) = -(c / r) := div_neg _
      have h4 := div_le_div_of_nonneg_left hc.le (neg_pos.2 h2) (show -r ≤ x by linarith)
      rw [hxn] at h; linarith
  · intro h
    by_cases h0 : r = 0
    · exact Or.inl h0
    refine Or.inr ⟨h0, ?_⟩
    rw [hxn]
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · have h2 : r < -x := by
        by_contra hn
        exact h ⟨not_lt.1 hn, h1⟩
      have h3 : c / (-r) = -(c / r) := div_neg _
      have h4 := (div_lt_div_iff_of_pos_left hc (neg_pos.2 h1) hx).2 (show x < -r by linarith)
      linarith
    · linarith [div_pos hc h1, div_pos hc hx]

end CriticalFK.P1055
