import CriticalFK.P281Len
import CriticalFK.P281Quad
import CriticalFK.P110Mark
import CriticalFK.P149BoundaryLaw
import CriticalFK.P99Limit

/-! P430: `D_2 = ∫ ds/s` (critical disk of S04 with perimeter `s`), as measures on fields, without hypotheses. The disk of perimeter `s` is
the shape with maximum 0 plus the constant `log s - log (b V)`, and `dm = ds/s`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal NNReal

namespace CriticalFK.P430
open S41 S04

theorem per_pos : ∀ᵐ ω ∂noise, 0 < (shapePerimeter 2 ω).toReal :=
  ((P149.untilted_limit.2.1 2 (Or.inr rfl)).2.2).mono fun _ h => ENNReal.toReal_pos h.2.2.1.ne' h.2.2.2.ne

theorem drift_two : wedgeDrift 2 2 = 0 := by unfold wedgeDrift; norm_num

theorem strip_shape : ∀ᵐ ω ∂noise, ofStrip 2 (stripShape 2 ω) = beadShape 2 2 ω := by
  have hd : S04.drift 2 = 0 := by unfold S04.drift Q QuantumZipper.Qc; norm_num
  filter_upwards [P281.noise_good] with ω hω
  have hc : Continuous (hat 2 (S04.drift 2) ω.1) := (SRO3.hat_good zero_le_two (S04.drift 2) hω).1
  have e : stripShape 2 ω = toStrip 2 (radField 2 (hat 2 (S04.drift 2) ω.1) ω.2) := (S06O2.chg_radField hc 2 ω.2).symm
  rw [e, S06P9.ofStrip_toStrip, hd]
  show _ = radField 2 (fun x => 0 + hat 2 (wedgeDrift 2 2) ω.1 x) ω.2
  rw [drift_two]; simp only [zero_add]

theorem disk_const : ∀ᵐ ω ∂noise, ∀ s : ℝ, 0 < s → ofStrip 2 (S04.diskField 2 s ω) =
    beadOf 2 (wedgeDrift 2 2) 2 (ω, Real.log s - Real.log (boundaryScale 2 * (shapePerimeter 2 ω).toReal)) := by
  have hb := P99.scale_pos P149.untilted_limit P149.vanishing_tilt (γ := 2) (Or.inr rfl)
  filter_upwards [per_pos, strip_shape, P281.noise_good] with ω h1 h2 h3 s hs
  rw [P281.bead_eq_shift 2 2 h3, ← h2]
  have e : perimeterShift 2 (s / boundaryScale 2) (shapePerimeter 2 ω) =
      Real.log s - Real.log (boundaryScale 2 * (shapePerimeter 2 ω).toReal) := by
    unfold perimeterShift
    rw [div_div, Real.log_div hs.ne' (mul_pos hb h1).ne']; ring
  unfold S04.diskField
  rw [e]
  exact S08J.chg_shift S06P9.conf_log _ _

theorem D2_int {G : HField → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ h, G h ∂D2 = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s⁻¹ * ∫⁻ h, G h ∂diskHalfLaw 2 s := by
  let P : Measure ((TwoSided × HField) × ℝ) := noise.prod volume
  have hh : S41.heightLaw (wedgeDrift 2 2) = volume := by unfold S41.heightLaw; rw [drift_two]; simp
  have ha : AEMeasurable (beadOf 2 (wedgeDrift 2 2) (U := hWin) 2) P := by
    have := aemeasurable_beadOf 2 2; rwa [hh] at this
  have hD : D2 = P.map (beadOf 2 (wedgeDrift 2 2) 2) := by
    show (noise.prod (S41.heightLaw (wedgeDrift 2 2))).map _ = _; rw [hh]
  have hs : shapeLaw 2 = noise := ite_eq_left rfl
  have hl : ∀ s, ∫⁻ h, G h ∂diskHalfLaw 2 s = ∫⁻ ω, G (ofStrip 2 (S04.diskField 2 s ω)) ∂noise := fun s => by
    unfold diskHalfLaw
    rw [hs]
    exact lintegral_map hG ((P91.measurable_ofStrip 2).comp (P110.measurable_field 2 s))
  have mj : Measurable fun p : ℝ × StripNoise => ENNReal.ofReal p.1⁻¹ * G (ofStrip 2 (S04.diskField 2 p.1 p.2)) :=
    measurable_fst.inv.ennreal_ofReal.mul (hG.comp ((P91.measurable_ofStrip 2).comp (measurable_fst.comp (P101.measurable_state 2))))
  have e1 : ∫⁻ h, G h ∂D2 = ∫⁻ ω, (∫⁻ m, G (beadOf 2 (wedgeDrift 2 2) 2 (ω, m))) ∂noise := by
    have a1 : ∫⁻ h, G h ∂D2 = ∫⁻ p, G (beadOf 2 (wedgeDrift 2 2) 2 p) ∂P := by rw [hD]; exact lintegral_map' hG.aemeasurable ha
    exact a1.trans (lintegral_prod _ (hG.comp_aemeasurable ha))
  have e2 : ∀ s : ℝ, ENNReal.ofReal s⁻¹ * ∫⁻ h, G h ∂diskHalfLaw 2 s =
      ∫⁻ ω, ENNReal.ofReal s⁻¹ * G (ofStrip 2 (S04.diskField 2 s ω)) ∂noise := fun s => by
    rw [hl]; exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  simp only [e2]
  rw [e1, lintegral_lintegral_swap (f := fun s ω => ENNReal.ofReal s⁻¹ * G (ofStrip 2 (S04.diskField 2 s ω))) mj.aemeasurable]
  refine lintegral_congr_ae (disk_const.mono fun ω hω => ?_)
  refine (P281.height_int (Real.log (boundaryScale 2 * (shapePerimeter 2 ω).toReal)) fun m => G (beadOf 2 (wedgeDrift 2 2) 2 (ω, m))).trans ?_
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  simp only [hω s hs]

theorem disk_limit : S04.L4_4_limit := P99.L4_4_limit_of P149.local_chaos P149.untilted_limit P149.vanishing_tilt

end CriticalFK.P430
