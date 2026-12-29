import CriticalFK.S01StatementsCylinder
import CriticalFK.P08StripStationarity

noncomputable section
open MeasureTheory Set IGBlueprint MoT MoT.Anc
open scoped ENNReal

namespace CriticalFK.P08

theorem charged_lateral_eq (γ : ℝ) (h : S01.CylinderField) :
    S01.chargedCylinder (ST2.QGamma γ) h = latField γ h := by
  have hc : ContinuousOn (fun z : ℂ => ST2.QGamma γ * Real.log ‖z‖)
      (points deletedPlane) :=
    continuousOn_const.mul (ContinuousOn.log continuous_norm.continuousOn
      fun z hz => norm_ne_zero_iff.2 (by
        rw [S03A6B.points_del] at hz
        exact hz))
  rw [S01.chargedCylinder, S03A6B.latField_eq, sub_eq_add_neg,
    ← S03S2.reg_neg (S03S2.loc_cont hc)]
  congr 1
  apply S03S2.reg_congr
  intro z hz
  simp [S03A6B.lg, ST2.QGamma, MoT.Q, QuantumZipper.Qc]

theorem cylinderSlab_eq_band (x : ℝ) : S01.cylinderSlab x (x + 1) = Anc.band x := by
  ext z
  constructor
  · rintro ⟨hz, hl⟩
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    exact ⟨(Real.le_log_iff_exp_le hn).1 hl.1, (Real.log_le_iff_le_exp hn).1 hl.2⟩
  · intro hz
    exact ⟨by
      have hn := band_deleted x hz
      rwa [S03A6B.points_del] at hn, band_log hz⟩

theorem cylinder_mass_eq (γ x : ℝ) (ω : S01.ShapeSample) :
    S01.cylinderChaos γ (S01.lateralField ω) (S01.cylinderSlab x (x + 1)) =
      F12.normalizedStripMass γ x ω.2.2 := by
  rw [S01.cylinderChaos, charged_lateral_eq, cylinderSlab_eq_band]
  simp only [S01.normalizedChaos, Measure.smul_apply, smul_eq_mul,
    S01.lateralField, F12.normalizedStripMass, F12.areaDivisor, planeArea,
    restrict_lateral, div_eq_mul_inv, mul_comm]

theorem shape_lateral_map : S01.shapeLaw.map (fun ω => ω.2.2) = S01.lateralLaw := by
  change (S01.vectorWiener.prod (S01.vectorWiener.prod S01.lateralLaw)).map
    (Prod.snd ∘ Prod.snd) = _
  rw [← Measure.map_map measurable_snd measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul,
    Measure.map_snd_prod, measure_univ, one_smul]

theorem cylinder_moment_eq (γ x s : ℝ) :
    S01.Moment S01.shapeLaw s (fun ω =>
      S01.cylinderChaos γ (S01.lateralField ω) (S01.cylinderSlab x (x + 1))) =
      ∫⁻ h, F12.normalizedStripMass γ x h ^ s ∂gaussField ⊤ latC := by
  simp only [S01.Moment, cylinder_mass_eq]
  have hm : Measurable (fun h => F12.normalizedStripMass γ x h ^ s) :=
    (strip_mass_measurable γ x).pow_const s
  calc
    _ = ∫⁻ h, F12.normalizedStripMass γ x h ^ s
        ∂(S01.shapeLaw.map (fun ω : S01.ShapeSample => ω.2.2)) :=
      (lintegral_map hm (measurable_snd.comp measurable_snd)).symm
    _ = _ := by rw [shape_lateral_map]; rfl

end CriticalFK.P08
