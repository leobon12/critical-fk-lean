import CriticalFK.P54GlobalGood
import CriticalFK.P11SphereCharts
import CriticalFK.P11LocalRemoval
import CriticalFK.P65Coordinates

/-! P637: Sobolev regularity of the critical cylinder, including its finite end. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P637
open S01 ST2 MoT.S03S2 MoT.S06O2 Lib.N2_3

theorem goodPath_reverse {X : ℝ → ℝ} (hX : GoodPath X) :
    GoodPath (fun t => X (-t)) := by
  obtain ⟨hc, C, hC, hb⟩ := hX
  exact ⟨hc.comp continuous_neg, C, hC, fun t => by simpa using hb (-t)⟩

theorem localField_eq_of_deleted {q : ℝ} {H : HMinusOne} {k : PlaneField}
    (hk : NegSobolev (1 / 8) k)
    (he : restrictField deletedPlane (localField q H) = restrictField deletedPlane k) :
    localField q H = k := by
  rw [← P11.restrict_top (localField q H)]
  apply P11.localField_remove_point hk 0
  intro φ hφ
  have hs : tsupport φ ⊆ points deletedPlane := fun z hz =>
    S03F3.mem_deleted z |>.2 (fun he => hφ (he ▸ hz))
  have hv := congrArg (fun h : Fld deletedPlane => h (asTest deletedPlane φ)) he
  rw [Lib.N21_2Fin.restrict_eval le_top _ _ φ (coe_asTest φ hs).symm,
    Lib.N21_2Fin.restrict_eval le_top _ _ φ (coe_asTest φ hs).symm] at hv
  simpa only [P11.restrict_top] using hv

def criticalRadial (ω : ShapeSample) (t : ℝ) : ℝ :=
  -radialDeficit 0 ω t - Real.log (criticalTotal ω).toReal / 2

theorem criticalRadial_good {ω : ShapeSample} (hr : GoodPath (radialDeficit 0 ω)) :
    GoodPath (criticalRadial ω) := by
  change GoodPath (fun t => -radialDeficit 0 ω t - Real.log (criticalTotal ω).toReal / 2)
  simpa only [criticalRadial, sub_eq_add_neg, neg_div] using
    P49.goodPath_add (P49.goodPath_neg hr)
      (P49.goodPath_const (-Real.log (criticalTotal ω).toReal / 2))

theorem criticalCylinder_eq_rad {ω : ShapeSample}
    (hr : GoodPath (radialDeficit 0 ω)) (hY : NegSobolev (1 / 8) ω.2.2)
    (hrep : RoundCylinderRep 2 (criticalCylinderField ω) (criticalCylinderState ω).1) :
    localField 2 (criticalCylinderState ω).1 = radField 2 (criticalRadial ω) ω.2.2 := by
  apply localField_eq_of_deleted (S15O3.radField_neg 2 (criticalRadial_good hr) hY)
  rw [P49.localField_round_rep hrep, S04C1.rest_rad le_top (criticalRadial_good hr)]
  have hR := S15O3.L2On.loc (S15O3.l2_path (U := deletedPlane) hr)
  have hc := (locallyIntegrable_const (μ := (volume : Measure ℂ))
    (-Real.log (criticalTotal ω).toReal / 2)).locallyIntegrableOn (points deletedPlane)
  have ht := S15O3.L2On.loc (S15O3.l2_path (U := deletedPlane) (P49.goodPath_linear 2))
  unfold chargedCylinder criticalCylinderField cylinderShape shift radField
  simp only [sub_eq_add_neg]
  rw [← reg_neg hR, ← reg_neg ht]
  simp only [add_assoc]
  rw [← reg_add3 (f := fun z => -radialDeficit 0 ω (Real.log ‖z‖))
    (g := fun _ => -Real.log (criticalTotal ω).toReal / 2)
    (k := fun z => -(2 * Real.log ‖z‖)) hR.neg hc ht.neg]
  congr 1
  apply reg_congr
  intro z hz
  norm_num [criticalRadial, Q, QuantumZipper.Qc]
  ring

theorem criticalCylinder_sobolev :
    ∀ᵐ ω ∂shapeLaw, NegSobolev (1 / 8) (localField 2 (criticalCylinderState ω).1) := by
  have hlat := (Measure.quasiMeasurePreserving_snd
    (μ := vectorWiener) (ν := vectorWiener.prod lateralLaw)).ae
    (Measure.quasiMeasurePreserving_snd.ae P43.lateral_scalar_spec)
  have hsob := (Measure.quasiMeasurePreserving_snd
    (μ := vectorWiener) (ν := vectorWiener.prod lateralLaw)).ae
    (Measure.quasiMeasurePreserving_snd.ae S15O3.ae_latC)
  filter_upwards [P49.radialDeficit_good, hlat, hsob, P54.critical_round_rep]
    with ω hr hl hs hrep
  have hX := P49.goodPath_add (P49.goodPath_add (P49.goodPath_neg (hr 0))
    (P49.goodPath_const (-Real.log (criticalTotal ω).toReal / 2)))
    (P49.goodPath_logcosh 2)
  rw [localField, P54.round_rep_scalar_formula (hr 0) hl hrep]
  apply S15O3.add_cont
  · exact (continuous_const.mul
      (P10.ground_continuous.log (fun z => (P10.ground_pos z).ne'))).continuousOn
  · norm_num
  · apply Lib.N9_5Fin.neg_add hs
    simpa only [sub_eq_add_neg, neg_div] using
      (S15O3.neg_l2 (s := (1 / 8 : ℝ)) (S15O3.l2_path (U := ⊤) hX) (by norm_num))

end CriticalFK.P637
