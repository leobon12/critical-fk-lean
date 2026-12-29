import CriticalFK.P49CoordinateShift
import CriticalFK.P11Background

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P49
open ST2 S01 MoT.S06O2 MoT.S03S2

theorem goodPath_linear (q : ℝ) : GoodPath (fun t : ℝ => q * t) := by
  refine ⟨continuous_const.mul continuous_id, |q|, abs_nonneg _, fun t => ?_⟩
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  nlinarith [abs_nonneg t, sq_nonneg |t|, pow_nonneg (abs_nonneg t) 3]

theorem localField_round_rep {q : ℝ} {h : CylinderField} {H : HMinusOne}
    (hH : RoundCylinderRep q h H) :
    restrictField deletedPlane (localField q H) = chargedCylinder q h := by
  have hl := MoT.S15O3.L2On.loc (MoT.S15O3.l2_path
    (U := deletedPlane) (goodPath_linear q))
  have hc := MoT.S15O3.L2On.loc (MoT.S15O3.l2_path
    (U := deletedPlane) (goodPath_logcosh q))
  have hb : LocallyIntegrableOn (fun z : ℂ => q / 2 * Real.log (ground z))
      (points deletedPlane) (volume : Measure ℂ) :=
    (P11.background_continuous q).locallyIntegrable.locallyIntegrableOn _
  have hbt : LocallyIntegrableOn (fun z : ℂ => q / 2 * Real.log (ground z))
      (points ⊤) (volume : Measure ℂ) :=
    (P11.background_continuous q).locallyIntegrable.locallyIntegrableOn _
  rw [localField, rest_add le_top, rest_reg le_top hbt, hH,
    add_assoc, ← reg_add hc hb, chargedCylinder, sub_eq_add_neg, ← reg_neg hl]
  congr 1
  apply reg_congr
  intro z hz
  have h0 : z ≠ 0 := by simpa [points, deletedPlane, win] using hz
  have he := round_correction q h0
  dsimp only
  linarith

theorem centeredPlaneField_restrict (γ : ℝ) {ω : ShapeSample}
    (hr : GoodPath (radialDeficit (drift γ) ω)) :
    restrictField deletedPlane (centeredPlaneField γ ω) =
      chargedCylinder (QGamma γ) (cylinderField γ ω) := by
  have hX : GoodPath (fun t => -radialDeficit (drift γ) ω t + -(QGamma γ * t)) :=
    goodPath_add (goodPath_neg hr) (goodPath_neg (goodPath_linear (QGamma γ)))
  have hXi := MoT.S15O3.L2On.loc (MoT.S15O3.l2_path (U := ⊤) hX)
  have hR := MoT.S15O3.L2On.loc (MoT.S15O3.l2_path (U := deletedPlane) hr)
  have hQ := MoT.S15O3.L2On.loc (MoT.S15O3.l2_path
    (U := deletedPlane) (goodPath_linear (QGamma γ)))
  have hg : regular deletedPlane (fun z => -radialDeficit (drift γ) ω (Real.log ‖z‖) -
      QGamma γ * Real.log ‖z‖) =
      -regular deletedPlane (fun z => radialDeficit (drift γ) ω (Real.log ‖z‖)) -
      regular deletedPlane (fun z => QGamma γ * Real.log ‖z‖) := by
    simp only [sub_eq_add_neg]
    rw [reg_add (f := fun z => -radialDeficit (drift γ) ω (Real.log ‖z‖))
      (g := fun z => -(QGamma γ * Real.log ‖z‖)) hR.neg hQ.neg,
      reg_neg hR, reg_neg hQ]
  rw [centeredPlaneField, Lib.N25_2.restrictField_shift, planeShape, rest_add le_top,
    rest_reg le_top (by simpa only [sub_eq_add_neg] using hXi), hg]
  unfold chargedCylinder cylinderField cylinderShape lateralField shift
  abel

theorem scalarize_centeredPlaneField (γ : ℝ) {ω : ShapeSample}
    (hr : GoodPath (radialDeficit (drift γ) ω))
    (hreg : ∃ H, localField (QGamma γ) H = centeredPlaneField γ ω)
    (hrep : RoundCylinderRep (QGamma γ) (cylinderField γ ω)
      (subcriticalCylinderState γ ω).1) :
    scalarize (QGamma γ) (centeredPlaneField γ ω) = (subcriticalCylinderState γ ω).1 := by
  apply restricted_scalar_injective
  have he := congrArg (restrictField deletedPlane) (scalarize_spec _ _ hreg)
  rw [centeredPlaneField_restrict γ hr, ← localField_round_rep hrep,
    localField, localField, rest_add le_top, rest_add le_top] at he
  exact add_right_cancel he

end CriticalFK.P49
