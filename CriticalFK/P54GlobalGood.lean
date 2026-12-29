import CriticalFK.P54CylinderBase
import CriticalFK.P49CenteredScalar
import CriticalFK.P240Local

/-! Global circle-average regularity of the critical cylinder, including its ends. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P54
open S01 ST2 MoT.S03S2 MoT.S06O2

theorem background_logBound : P240.LogBound (fun z => Real.log (ground z)) := by
  have hpath := P49.goodPath_add (P49.goodPath_linear (-2))
    (P49.goodPath_logcosh (-2))
  obtain ⟨C, hC, hb⟩ := P240.logBound_path hpath
  refine ⟨C + |Real.log 4|, by positivity, fun z => ?_⟩
  by_cases hz : z = 0
  · subst z
    simpa [ground] using (le_add_of_nonneg_left hC : |Real.log 4| ≤ C + |Real.log 4|)
  · have he := P49.round_correction 2 hz
    have he' : Real.log (ground z) = -2 * Real.log ‖z‖ + -2 * Real.log (Real.cosh (Real.log ‖z‖)) := by
      norm_num at he
      linarith
    dsimp only
    rw [he']
    exact (hb z).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (by positivity))

theorem round_rep_scalar_formula {ω : ShapeSample}
    (hr : GoodPath (radialDeficit 0 ω))
    (hl : scalarPlane (scalarize 0 ω.2.2) = ω.2.2)
    (hrep : RoundCylinderRep 2 (criticalCylinderField ω) (criticalCylinderState ω).1) :
    scalarPlane (criticalCylinderState ω).1 = ω.2.2 + regular ⊤
      (fun z => -radialDeficit 0 ω (Real.log ‖z‖) - Real.log (criticalTotal ω).toReal / 2 +
        2 * Real.log (Real.cosh (Real.log ‖z‖))) := by
  let c := -Real.log (criticalTotal ω).toReal / 2
  let X := fun t => -radialDeficit 0 ω t + c + 2 * Real.log (Real.cosh t)
  have hX : GoodPath X := P49.goodPath_add (P49.goodPath_add (P49.goodPath_neg hr)
    (P49.goodPath_const c)) (P49.goodPath_logcosh 2)
  obtain ⟨R, hR⟩ := P49.goodPath_scalar hX
  have hK : RoundCylinderRep 2 (criticalCylinderField ω) (scalarize 0 ω.2.2 + R) := by
    unfold RoundCylinderRep
    rw [P10.scalarPlane_add, hl, hR, rest_add le_top,
      rest_reg le_top (MoT.S15O3.L2On.loc (MoT.S15O3.l2_path hX))]
    have hi := MoT.S15O3.L2On.loc (MoT.S15O3.l2_path (U := deletedPlane) hr)
    have hc := (locallyIntegrable_const (μ := (volume : Measure ℂ)) c).locallyIntegrableOn
      (points deletedPlane)
    have hq := MoT.S15O3.L2On.loc (MoT.S15O3.l2_path (U := deletedPlane) (P49.goodPath_logcosh 2))
    change lateralField ω + regular deletedPlane
      (fun z => -radialDeficit 0 ω (Real.log ‖z‖) + c + 2 * Real.log (Real.cosh (Real.log ‖z‖))) = _
    rw [reg_add (f := fun z => -radialDeficit 0 ω (Real.log ‖z‖) + c)
      (g := fun z => 2 * Real.log (Real.cosh (Real.log ‖z‖))) (hi.neg.add hc) hq,
      reg_add (f := fun z => -radialDeficit 0 ω (Real.log ‖z‖)) (g := fun _ => c) hi.neg hc,
      reg_neg hi]
    unfold criticalCylinderField shift cylinderShape
    dsimp only [c]
    abel
  rw [P49.roundCylinderScalar_unique _ _ hrep hK, P10.scalarPlane_add, hl, hR]
  congr 1
  apply reg_congr
  intro z hz
  dsimp only [X, c]
  ring

theorem criticalCylinder_sphereGood :
    ∀ᵐ ω ∂shapeLaw, P240.SphereGood (localField 2 (criticalCylinderState ω).1) := by
  have hlat := (Measure.quasiMeasurePreserving_snd
    (μ := vectorWiener) (ν := vectorWiener.prod lateralLaw)).ae
    (Measure.quasiMeasurePreserving_snd.ae P43.lateral_scalar_spec)
  have hgood := (Measure.quasiMeasurePreserving_snd
    (μ := vectorWiener) (ν := vectorWiener.prod lateralLaw)).ae
    (Measure.quasiMeasurePreserving_snd.ae P240.lateral_good_ae)
  filter_upwards [P49.radialDeficit_good, hlat, hgood, critical_round_rep] with ω hr hl hg hrep
  have hX := P49.goodPath_add (P49.goodPath_add (P49.goodPath_neg (hr 0))
    (P49.goodPath_const (-Real.log (criticalTotal ω).toReal / 2))) (P49.goodPath_logcosh 2)
  have hcont : ContinuousOn (fun z : ℂ => Real.log ‖z‖) ({0}ᶜ : Set ℂ) :=
    continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 hz
  rw [localField, round_rep_scalar_formula (hr 0) hl hrep]
  have hg' := hg.add (hX.1.comp_continuousOn hcont) (P240.logBound_path hX)
  have hb : (fun z : ℂ => 2 / 2 * Real.log (ground z)) = fun z => Real.log (ground z) := by
    funext z; norm_num
  rw [hb]
  apply P240.SphereGood.add
  · simpa only [Function.comp_def, sub_eq_add_neg, neg_div] using hg'
  · exact (P10.ground_continuous.log (fun z => (P10.ground_pos z).ne')).continuousOn
  · exact background_logBound

end CriticalFK.P54
