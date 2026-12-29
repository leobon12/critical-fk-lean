import CriticalFK.P281Len
import CriticalFK.P281Quad
import CriticalFK.P110Mark
import CriticalFK.P99Limit
import CriticalFK.P97Whitney
import CriticalFK.P98Tilt
import CriticalFK.P98Limit

/-! P281, part G: `D_2 = ∫ dl/l` (critical disk of S04 with perimeter `l`), as measures on fields. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal NNReal

namespace CriticalFK.P281
open S41 S04

theorem lim_of (hu : S04.U4_2_local_chaos) : S04.U4_2_untilted_limit := P98.U4_2_untilted_limit_of hu P97.U4_2_whitney_of
theorem tilt_of (hu : S04.U4_2_local_chaos) : S04.U4_2_vanishing_tilt := P98.U4_2_vanishing_tilt_of (lim_of hu)
theorem limit_of (hu : S04.U4_2_local_chaos) : S04.L4_4_limit := P99.L4_4_limit_of hu (lim_of hu) (tilt_of hu)

theorem scale_pos (hu : S04.U4_2_local_chaos) : 0 < boundaryScale 2 := by
  rw [P99.scale_two]; exact (P99.scale_critical (lim_of hu) (tilt_of hu)).1

theorem per_pos (hu : S04.U4_2_local_chaos) : ∀ᵐ ω ∂noise, 0 < (shapePerimeter 2 ω).toReal :=
  (((lim_of hu).2.1 2 (Or.inr rfl)).2.2).mono fun _ h => ENNReal.toReal_pos h.2.2.1.ne' h.2.2.2.ne

theorem drift_two : wedgeDrift 2 2 = 0 := by unfold wedgeDrift; norm_num

theorem strip_shape_two : ∀ᵐ ω ∂noise, ofStrip 2 (stripShape 2 ω) = beadShape 2 2 ω := by
  have hd : S04.drift 2 = 0 := by unfold S04.drift Q QuantumZipper.Qc; norm_num
  filter_upwards [noise_good] with ω hω
  have hc : Continuous (hat 2 (S04.drift 2) ω.1) := (SRO3.hat_good zero_le_two (S04.drift 2) hω).1
  have e : stripShape 2 ω = toStrip 2 (radField 2 (hat 2 (S04.drift 2) ω.1) ω.2) := (S06O2.chg_radField hc 2 ω.2).symm
  rw [e, S06P9.ofStrip_toStrip, hd]
  show _ = radField 2 (fun x => 0 + hat 2 (wedgeDrift 2 2) ω.1 x) ω.2
  rw [drift_two]; simp only [zero_add]

/-- The disk of perimeter `l` is the shape with the height `log l - log (b V)`. -/
theorem disk_shift (hu : S04.U4_2_local_chaos) : ∀ᵐ ω ∂noise, ∀ l : ℝ, 0 < l → ofStrip 2 (S04.diskField 2 l ω) =
    beadOf 2 (wedgeDrift 2 2) 2 (ω, Real.log l - Real.log (boundaryScale 2 * (shapePerimeter 2 ω).toReal)) := by
  have hb := scale_pos hu
  filter_upwards [per_pos hu, strip_shape_two, noise_good] with ω h1 h2 h3 l hl
  rw [bead_eq_shift 2 2 h3, ← h2]
  have e : perimeterShift 2 (l / boundaryScale 2) (shapePerimeter 2 ω) =
      Real.log l - Real.log (boundaryScale 2 * (shapePerimeter 2 ω).toReal) := by
    unfold perimeterShift
    rw [div_div, Real.log_div hl.ne' (mul_pos hb h1).ne']; ring
  unfold S04.diskField
  rw [e]
  exact S08J.chg_shift S06P9.conf_log _ _

theorem measurable_half (G : HField → ℝ≥0∞) (hG : Measurable G) :
    Measurable fun p : ℝ × StripNoise => G (ofStrip 2 (S04.diskField 2 p.1 p.2)) :=
  hG.comp ((P91.measurable_ofStrip 2).comp (measurable_fst.comp (P101.measurable_state 2)))

theorem D2_int (hu : S04.U4_2_local_chaos) {G : HField → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ h, G h ∂D2 = ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal l⁻¹ * ∫⁻ h, G h ∂diskHalfLaw 2 l := by
  have hh : S41.heightLaw (wedgeDrift 2 2) = volume := by
    unfold S41.heightLaw; rw [drift_two]; simp
  have ha := aemeasurable_beadOf 2 2
  rw [hh] at ha
  have hs : shapeLaw 2 = noise := ite_eq_left rfl
  have hl : ∀ l, ∫⁻ h, G h ∂diskHalfLaw 2 l = ∫⁻ ω, G (ofStrip 2 (S04.diskField 2 l ω)) ∂noise := fun l => by
    unfold diskHalfLaw
    rw [hs]
    exact lintegral_map hG ((P91.measurable_ofStrip 2).comp (P110.measurable_field 2 l))
  have mj := measurable_half G hG
  unfold D2 beadLaw
  rw [hh, lintegral_map' hG.aemeasurable ha,
    lintegral_prod (fun z : Noise × ℝ => G (beadOf 2 (wedgeDrift 2 2) 2 z)) (hG.comp_aemeasurable ha)]
  simp only [hl]
  have h1 : ∀ l : ℝ, ENNReal.ofReal l⁻¹ * ∫⁻ ω, G (ofStrip 2 (S04.diskField 2 l ω)) ∂noise =
      ∫⁻ ω, ENNReal.ofReal l⁻¹ * G (ofStrip 2 (S04.diskField 2 l ω)) ∂noise := fun l =>
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  simp only [h1]
  have m2 : Measurable fun p : ℝ × StripNoise => ENNReal.ofReal p.1⁻¹ * G (ofStrip 2 (S04.diskField 2 p.1 p.2)) :=
    (measurable_fst.inv.ennreal_ofReal).mul mj
  rw [lintegral_lintegral_swap (f := fun l ω => ENNReal.ofReal l⁻¹ * G (ofStrip 2 (S04.diskField 2 l ω))) m2.aemeasurable]
  refine lintegral_congr_ae ((disk_shift hu).mono fun ω hω => ?_)
  show ∫⁻ m, G (beadOf 2 (wedgeDrift 2 2) 2 (ω, m)) = _
  rw [height_int (Real.log (boundaryScale 2 * (shapePerimeter 2 ω).toReal)) fun m => G (beadOf 2 (wedgeDrift 2 2) 2 (ω, m))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
  simp only [hω l hl]

end CriticalFK.P281
