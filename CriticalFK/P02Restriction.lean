import CriticalFK.P02LocalTransfer
import CriticalFK.P40Reference
import CriticalFK.P40Local
import LQGMetric.Field.GFFLaw

/-! Restriction and normalization of the two local-law observations. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

variable {U V W : Window}

theorem restrictField_restrict (hVW : V ≤ W) (hWU : W ≤ U) (h : Fld U) :
    restrictField V (restrictField W h) = restrictField V h := by
  simp only [IGBlueprint.Lib.N25_2.restrictField_eq hWU,
    IGBlueprint.Lib.N25_2.restrictField_eq hVW,
    IGBlueprint.Lib.N25_2.restrictField_eq (hVW.trans hWU)]
  exact IGBlueprint.Lib.N25_2.restrictDist_restrictDist hVW hWU h

theorem restrictField_eq_restrictTo (V : Window) (h : LQGMetric.DistC) :
    restrictField V h = LQGMetric.restrictTo V h := by
  apply DFunLike.ext
  intro φ
  rw [IGBlueprint.Lib.N2_3R.restrictField_apply le_top,
    IGBlueprint.Lib.N2_3R.asTest_eq le_top]
  rfl

theorem restrictField_shift_general (hVU : V ≤ U) (h : Fld U) (c : ℝ) :
    restrictField V (shift h c) = shift (restrictField V h) c := by
  apply DFunLike.ext
  intro φ
  rw [IGBlueprint.Lib.N2_3R.restrictField_apply hVU, shift_apply, shift_apply,
    IGBlueprint.Lib.N2_3R.restrictField_apply hVU]
  congr 2
  congr 1
  ext z
  rw [IGBlueprint.Lib.N2_3R.asTest_eq hVU]
  simp [IGBlueprint.Lib.N2_3R.incl, TestFunction.monoCLM_apply, hVU]

theorem moduloConstants_shift (h : Fld U) (c : ℝ) :
    moduloConstants U (shift h c) = moduloConstants U h := by
  funext φ
  simp only [moduloConstants, shift_apply, φ.2, mul_zero, add_zero]

theorem moduloConstants_centered (ρ : Test U) (h : Fld U) :
    moduloConstants U (centered ρ h) = moduloConstants U h :=
  moduloConstants_shift h _

theorem modulo_law_ac_iff_centered (ρ : Test U) (hρ : (∫ z : ℂ, ρ z) = 1)
    (μ ν : Measure (Fld U)) :
    μ.map (moduloConstants U) ≪ ν.map (moduloConstants U) ↔
      μ.map (centered ρ) ≪ ν.map (centered ρ) := by
  refine ⟨centered_law_absolutelyContinuous ρ hρ μ ν, fun h => ?_⟩
  have hm := h.map (f := moduloConstants U) measurable_moduloConstants
  simpa only [Measure.map_map measurable_moduloConstants (measurable_centered ρ),
    Function.comp_def, moduloConstants_centered] using hm

/-- Restricting the mean-zero observations is measurable in those observations. -/
theorem measurable_modulo_restrict (hVU : V ≤ U) :
    Measurable[MeasurableSpace.comap (moduloConstants U) inferInstance]
      (fun h : Fld U => moduloConstants V (restrictField V h)) := by
  let : MeasurableSpace (Fld U) := MeasurableSpace.comap (moduloConstants U) inferInstance
  apply measurable_pi_iff.mpr
  intro φ
  let ψ : Test U := IGBlueprint.Lib.N2_3R.incl V U φ.1
  have he : (fun z : ℂ => ψ z) = φ.1 := by
    ext z
    simp [ψ, IGBlueprint.Lib.N2_3R.incl, TestFunction.monoCLM_apply, hVU]
  have hψ : (∫ z : ℂ, ψ z) = 0 := by rw [he]; exact φ.2
  have hm : Measurable (moduloConstants U) := Measurable.of_comap_le le_rfl
  convert (measurable_pi_iff.mp hm) ⟨ψ, hψ⟩ using 1
  funext h
  exact (IGBlueprint.Lib.N2_3R.restrictField_apply hVU h φ.1).trans
    (congrArg h (IGBlueprint.Lib.N2_3R.asTest_eq hVU φ.1))

/-- The local mean-zero law of a whole-plane GFF is independent of its pin. -/
theorem wholePlane_modulo_restrict_law (V : Window)
    (μ ν : Measure LQGMetric.DistC)
    (hμ : LQGMetric.IsWholePlaneGFF id μ) (hν : LQGMetric.IsWholePlaneGFF id ν) :
    μ.map (fun h => moduloConstants V (restrictField V h)) =
      ν.map (fun h => moduloConstants V (restrictField V h)) := by
  exact LQGMetric.GFFLaw.map_comp_eq_of_sigma0 (measurable_modulo_restrict le_top) hμ hν

end CriticalFK.P02
