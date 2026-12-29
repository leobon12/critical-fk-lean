import CriticalFK.P430Fine
import CriticalFK.P430Quant
import CriticalFK.S41StatementsSecond

/-! P430: `Q7_marks`. A mark at length `b` with `db` is a mark chosen by the length measure (`side_mark`), and the three marks are
exchangeable (`exch_D2`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped NNReal ENNReal Classical

namespace CriticalFK.P430
open S41

/-! ## Measurability of the moves -/

theorem pointAt_eq (s : Side) (b : ℝ) (h : HField) : pointAt 2 s b h = s.sign * q (S41.bank 2 h s) b := rfl

theorem measurable_bank (s : Side) (x : ℝ) : Measurable fun h : HField => S41.bank 2 h s (Ioc 0 x) := by
  have m1 : Measurable fun y : ℝ => s.sign * y := measurable_const.mul measurable_id
  have e : ∀ h : HField, S41.bank 2 h s (Ioc 0 x) = lenM 2 h ((fun y : ℝ => s.sign * y) ⁻¹' Ioc 0 x) := fun h => by
    unfold S41.bank
    rw [Measure.restrict_eq_self _ Ioc_subset_Ioi_self, Measure.map_apply m1 measurableSet_Ioc]
  simp only [e]
  exact (Measure.measurable_coe (m1 measurableSet_Ioc)).comp (P281.measurable_lenM 2)

theorem measurable_pointAt (s : Side) : Measurable fun p : HField × ℝ => pointAt 2 s p.2 p.1 :=
  measurable_const.mul (measurable_q (μ := fun p : HField × ℝ => S41.bank 2 p.1 s) (fun x => (measurable_bank s x).comp measurable_fst) measurable_snd)

theorem moveStart_eq (s : Side) (b : ℝ) (h : HField) : moveStart 2 s b h = sh h (pointAt 2 s b h) := rfl

theorem measurable_moveStart (s : Side) : Measurable fun p : HField × ℝ => moveStart 2 s p.2 p.1 := by
  simp only [moveStart_eq]
  exact Measurable.comp (g := fun p : HField × ℝ => sh p.1 p.2) (f := fun p : HField × ℝ => (p.1, pointAt 2 s p.2 p.1)) measurable_sh
    (measurable_fst.prodMk (measurable_pointAt s))

/-- Turn, move by a length which depends on the field, turn again. -/
theorem measurable_turned {M : ℝ → HField → HField} (hM : Measurable fun p : HField × ℝ => M p.2 p.1) {T : HField → HField} (hT : Measurable T)
    {L : HField → ℝ} (hL : Measurable L) : Measurable fun p : HField × ℝ => T (M (L p.1 - p.2) (T p.1)) :=
  hT.comp (hM.comp ((hT.comp measurable_fst).prodMk ((hL.comp measurable_fst).sub measurable_snd)))

theorem measurable_moveEnd : Measurable fun p : HField × ℝ => moveEnd 2 .left p.2 p.1 :=
  measurable_turned (M := moveStart 2 Side.left.opp) (T := turnField 2) (L := fun h => (len 2 .left h).toReal)
    (measurable_moveStart Side.left.opp) (P281.meas_turn 2) (P281.measurable_len 2 .left).ennreal_toReal

/-! ## A mark at length `b` -/

theorem sign_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]

theorem side_mark (s : Side) {h : HField} (H : h ∈ Fine) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ b in Ioo 0 (len 2 s h).toReal, f (pointAt 2 s b h, b) =
      ∫⁻ c, if 0 < s.sign * c then f (c, (nu h {t | 0 < s.sign * t ∧ s.sign * t < s.sign * c}).toReal) else 0 ∂nu h := by
  have hν : lenM 2 h = nu h := (nu_fine H).symm
  have m1 : Measurable fun y : ℝ => s.sign * y := measurable_const.mul measurable_id
  have hsq := sign_sq s
  let m : Measure ℝ := (nu h).map fun y => s.sign * y
  have : IsFiniteMeasure m := by show IsFiniteMeasure ((nu h).map _); infer_instance
  have ha : ∀ x, m {x} = 0 := fun x => by
    show ((nu h).map fun y => s.sign * y) {x} = 0
    rw [Measure.map_apply m1 (measurableSet_singleton x)]
    refine measure_mono_null (t := {s.sign * x}) (fun y hy => ?_) (nu_atom h _)
    have hy : s.sign * y = x := hy
    show y = s.sign * x
    rw [← hy, ← mul_assoc, hsq, one_mul]
  have eq : ∀ b, pointAt 2 s b h = s.sign * q m b := fun b => by
    have e0 : ∀ x : ℝ, S41.bank 2 h s (Ioc 0 x) = m (Ioc 0 x) := fun x => by
      unfold S41.bank
      rw [hν]; exact Measure.restrict_eq_self _ Ioc_subset_Ioi_self
    have el : level (S41.bank 2 h s) b = level m b := by
      unfold level
      ext x
      rw [mem_ofPred_eq, mem_ofPred_eq, e0 x]
    rw [pointAt_eq, q, el]; rfl
  have et : m (Ioi 0) = len 2 s h := by
    show ((nu h).map fun y => s.sign * y) (Ioi 0) = lenM 2 h s.ray
    rw [Measure.map_apply m1 measurableSet_Ioi, hν]; rfl
  have mG : Measurable fun c : ℝ => (m (Ioc 0 c)).toReal := ENNReal.measurable_toReal.comp
    (Monotone.measurable fun x y h => measure_mono (Ioc_subset_Ioc_right h))
  have h1 := quantile ha (f := fun p => f (s.sign * p.1, p.2)) (hf.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd))
  rw [et] at h1
  simp only [eq]
  have mI : Measurable fun c : ℝ => if 0 < c then f (s.sign * c, (m (Ioc 0 c)).toReal) else 0 :=
    Measurable.ite meas_pos (hf.comp ((measurable_const.mul measurable_id).prodMk mG)) measurable_const
  refine h1.trans ((lintegral_map mI m1).trans (lintegral_congr fun c => ?_))
  have e3 : m (Ioc 0 (s.sign * c)) = nu h {t | 0 < s.sign * t ∧ s.sign * t < s.sign * c} := by
    show ((nu h).map fun y => s.sign * y) _ = _
    rw [Measure.map_apply m1 measurableSet_Ioc]
    refine measure_congr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (nu_atom h c)] with t ht
    refine propext ⟨fun h2 => ⟨h2.1, lt_of_le_of_ne h2.2 fun h3 => ht ?_⟩, fun h2 => ⟨h2.1, h2.2.le⟩⟩
    have h4 := congrArg (fun x => s.sign * x) h3
    simp only [← mul_assoc, hsq, one_mul] at h4
    exact h4
  show (if 0 < s.sign * c then f (s.sign * (s.sign * c), (m (Ioc 0 (s.sign * c))).toReal) else 0) = _
  rw [e3, ← mul_assoc, hsq, one_mul]

/-- The mark is chosen by `db` on the left bank. -/
theorem N_int {g : HField × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p ∂(D2.prod volume).restrict {p : HField × ℝ | 0 < p.2 ∧ p.2 < (sideLens 2 p.1).1} =
      ∫⁻ h, (∫⁻ b in Ioo 0 (len 2 .left h).toReal, g (h, b)) ∂D2 := by
  have hA : MeasurableSet {p : HField × ℝ | 0 < p.2 ∧ p.2 < (sideLens 2 p.1).1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd ((P281.measurable_len 2 .left).ennreal_toReal.comp measurable_fst))
  rw [← lintegral_indicator hA, lintegral_prod _ (hg.indicator hA).aemeasurable]
  refine lintegral_congr fun h => ?_
  rw [← lintegral_indicator measurableSet_Ioo]; rfl

theorem reflect (L : ℝ) (g : ℝ → ℝ≥0∞) : ∫⁻ b in Ioo 0 L, g (L - b) = ∫⁻ b in Ioo 0 L, g b := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_sub_left_eq_self (fun b => (Ioo 0 L).indicator g b) L]
  refine lintegral_congr fun b => ?_
  have e : L - b ∈ Ioo 0 L ↔ b ∈ Ioo 0 L := by
    simp only [mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases hb : b ∈ Ioo 0 L
  · rw [indicator_of_mem hb, indicator_of_mem (e.2 hb)]
  · rw [indicator_of_notMem hb, indicator_of_notMem fun h => hb (e.1 h)]

section Three
variable {F : Bead 2 × ℝ → ℝ≥0∞} (hF : Measurable F) {h : HField} (H : h ∈ Fine)
include hF H

theorem third_mark : ∫⁻ b in Ioo 0 (sideLens 2 h).2, F (Bead.of 2 h, b) = Phi F 0 h := by
  refine (side_mark .right H (f := fun p => F (Bead.of 2 h, p.2)) (hF.comp (measurable_const.prodMk measurable_snd))).trans ?_
  refine lintegral_congr fun c => ?_
  show (if 0 < (1 : ℝ) * c then F (Bead.of 2 h, (nu h {t | 0 < (1 : ℝ) * t ∧ (1 : ℝ) * t < 1 * c}).toReal) else 0) =
    if 0 < c then F (Bead.of 2 h, (nu h {t | 0 < t ∧ t < c}).toReal) else 0
  simp only [one_mul]

theorem start_mark : ∫⁻ b in Ioo 0 (len 2 .left h).toReal, F (Bead.of 2 (moveStart 2 .left b h), b) = Phi F 2 h := by
  refine (side_mark .left H (f := fun p => F (Bead.of 2 (sh h p.1), p.2)) (hF.comp (((Bead.measurable_of 2).comp
    (measurable_sh.comp (measurable_const.prodMk measurable_fst))).prodMk measurable_snd))).trans ?_
  refine lintegral_congr fun c => ?_
  show (if 0 < (-1 : ℝ) * c then F (Bead.of 2 (sh h c), (nu h {t | 0 < (-1 : ℝ) * t ∧ (-1 : ℝ) * t < -1 * c}).toReal) else 0) =
    if c < 0 then F (Bead.of 2 (sh h c), (nu h {t | c < t ∧ t < 0}).toReal) else 0
  have e : {t : ℝ | 0 < (-1 : ℝ) * t ∧ (-1 : ℝ) * t < -1 * c} = {t | c < t ∧ t < 0} := by
    ext t; simp only [mem_ofPred_eq]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have e2 : 0 < (-1 : ℝ) * c ↔ c < 0 := by constructor <;> intro h <;> linarith
  rw [e]; simp only [e2]

theorem end_mark (H' : turnField 2 h ∈ Fine) :
    ∫⁻ b in Ioo 0 (len 2 .left h).toReal, F (Bead.of 2 (moveEnd 2 .left b h), (sideLens 2 h).2) = Phi F 1 h := by
  set R := (sideLens 2 h).2 with hR
  have mi : Measurable fun y : ℝ => -y⁻¹ := measurable_inv.neg
  have eL : len 2 .left h = len 2 .right (turnField 2 h) := by
    show S04.halfLength 2 h Side.left.ray = S04.halfLength 2 (turnField 2 h) Side.right.ray
    rw [← nu_fine H, ← nu_fine H', nu_turn, Measure.map_apply mi (P281.measurableSet_ray _)]
    congr 1; ext y
    show 0 < (-1 : ℝ) * y ↔ 0 < (1 : ℝ) * -y⁻¹
    rw [one_mul, neg_one_mul, neg_pos, neg_pos, inv_lt_zero]
  have eR : R = (nu h {t | 0 < t}).toReal := by
    show (S04.halfLength 2 h Side.right.ray).toReal = _
    rw [← nu_fine H]
    congr 2; ext y
    show 0 < (1 : ℝ) * y ↔ 0 < y
    rw [one_mul]
  let g : ℝ × ℝ → ℝ≥0∞ := fun p => F (Bead.of 2 (turnField 2 (sh (turnField 2 h) p.1)), R)
  have mg : Measurable g := hF.comp (((Bead.measurable_of 2).comp ((P281.meas_turn 2).comp
    (measurable_sh.comp (measurable_const.prodMk measurable_fst)))).prodMk measurable_const)
  have e1 : ∫⁻ b in Ioo 0 (len 2 .left h).toReal, F (Bead.of 2 (moveEnd 2 .left b h), R) =
      ∫⁻ b in Ioo 0 (len 2 .left h).toReal, g (pointAt 2 .right b (turnField 2 h), b) :=
    reflect (len 2 .left h).toReal fun b => g (pointAt 2 .right b (turnField 2 h), b)
  rw [e1, eL, side_mark .right H' mg, nu_turn, lintegral_map _ mi]
  · refine lintegral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (nu_atom h 0)] with c hc
    have hc : c ≠ 0 := hc
    show (if 0 < (1 : ℝ) * -c⁻¹ then F (Bead.of 2 (turnField 2 (sh (turnField 2 h) (-c⁻¹))), R) else 0) =
      if c < 0 then F (Bead.of 2 (mv h 0 c), (nu h {t | 0 < t}).toReal) else 0
    have e2 : 0 < (1 : ℝ) * -c⁻¹ ↔ c < 0 := by rw [one_mul, neg_pos, inv_lt_zero]
    simp only [e2]
    rw [turn_sh_turn h hc, eR]
  · refine Measurable.ite (measurableSet_lt measurable_const (measurable_const.mul measurable_id)) ?_ measurable_const
    show Measurable fun c : ℝ => g (c, (0 : ℝ))
    exact mg.comp (measurable_id.prodMk measurable_const)

end Three

/-- **Q7, three length-typical marks are exchangeable.** -/
theorem Q7_marks_of : CriticalFK.S41.Q7_marks := by
  refine ⟨measurable_moveEnd.aemeasurable, (measurable_moveStart .left).aemeasurable, fun F hF => ?_⟩
  have hb := Bead.measurable_of 2
  have hJ : ∫⁻ h, (∫⁻ b in Ioo 0 (sideLens 2 h).2, F (Bead.of 2 h, b)) ∂D2 = ∫⁻ h, Phi F 0 h ∂D2 :=
    lintegral_congr_ae (D2_fine.mono fun h H => third_mark hF H)
  refine ⟨?_, ?_⟩
  · rw [N_int (g := fun p => F (Bead.of 2 (moveEnd 2 .left p.2 p.1), (sideLens 2 p.1).2)) (hF.comp ((hb.comp measurable_moveEnd).prodMk
      ((P281.measurable_len 2 .right).ennreal_toReal.comp measurable_fst))), hJ, ← exch_D2 hF 1]
    refine lintegral_congr_ae ?_
    filter_upwards [D2_fine, D2_fine_turn] with h H H' using end_mark hF H H'
  · rw [N_int (g := fun p => F (Bead.of 2 (moveStart 2 .left p.2 p.1), p.2)) (hF.comp ((hb.comp (measurable_moveStart .left)).prodMk
      measurable_snd)), hJ, ← exch_D2 hF 2]
    refine lintegral_congr_ae ?_
    filter_upwards [D2_fine] with h H using start_mark hF H

end CriticalFK.P430
