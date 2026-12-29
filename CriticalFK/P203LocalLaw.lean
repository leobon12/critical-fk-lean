import CriticalFK.P203FieldLimit
import IGBlueprint.Lib.N21_2FinModA

/-! Compactly supported resonant tests identify the whole-plane quotient
law from its laws on centered balls. No separate phase-independence premise
is needed after those local laws have been identified. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.P203
open S10

theorem character_localField {V : Window} (hV : (points V).Nonempty)
    {φ : PlaneTest} (hφ : resonant commonPeriod φ)
    (hs : tsupport φ ⊆ points V) (J : AuxiliaryField) :
    (localField V J).character (⟨φ, φ.contDiff, φ.hasCompactSupport, hs⟩ : Test V) =
      J.character φ := by
  let : Fact (points V).Nonempty := ⟨hV⟩
  let ψ : Test V := ⟨φ, φ.contDiff, φ.hasCompactSupport, hs⟩
  have hp : resonant commonPeriod ψ := hφ
  change (reduceField commonPeriod (restrictField V J.rep)).character ψ = _
  rw [Lib.N21_2Fin.character_reduce commonPeriod_pos hp,
    Lib.N25_2.restrictField_eq le_top, InteractingSLE.GFF.restrictDist_apply]
  have he : InteractingSLE.GFF.testIncl V ⊤ ψ = φ := by
    ext z
    exact congrFun (InteractingSLE.GFF.coe_testIncl le_top ψ) z
  rw [he]
  rfl

/-- Equality on every centered ball specifies the complete scalar law,
including its uniform constant modulo the common period. -/
theorem eq_auxiliaryLaw_of_local (ν : Measure AuxiliaryField)
    [IsProbabilityMeasure ν]
    (hlocal : ∀ r : ℝ, 0 < r →
      ν.map (localField (win (Metric.ball (0 : ℂ) r))) =
        auxiliaryLaw.map (localField (win (Metric.ball (0 : ℂ) r)))) :
    ν = auxiliaryLaw := by
  apply Lib.N21_2.isWPField_unique commonPeriod_pos _ auxiliaryLaw_spec
  refine ⟨inferInstance, fun φ hφ => ?_⟩
  obtain ⟨r, hr, hs⟩ := φ.hasCompactSupport.isBounded.subset_ball_lt 0 (0 : ℂ)
  let V := win (Metric.ball (0 : ℂ) r)
  have hpoints : points V = Metric.ball 0 r := Lib.N25_2.points_ballWin 0 r
  have hV : (points V).Nonempty := ⟨0, hpoints.symm ▸ Metric.mem_ball_self hr⟩
  let : Fact (points V).Nonempty := ⟨hV⟩
  have hs' : tsupport φ ⊆ points V := hpoints.symm ▸ hs
  let ψ : Test V := ⟨φ, φ.contDiff, φ.hasCompactSupport, hs'⟩
  have hp : resonant commonPeriod ψ := hφ
  have hm : Measurable (localField V) :=
    (Lib.N21_2Fin.measurable_reduce _).comp
      ((Lib.N25_2.measurable_restrictField le_top).comp
        (Lib.N21_2.measurable_rep commonPeriod_pos))
  have hc := Lib.N21_2Fin.measurable_character commonPeriod_pos hp
  have hi (P : Measure AuxiliaryField) :
      (∫ x, x.character ψ ∂P.map (localField V)) = ∫ J, J.character φ ∂P := by
    rw [integral_map hm.aemeasurable hc.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ (character_localField hV hφ hs'))
  rw [← hi ν, hlocal r hr, hi auxiliaryLaw]
  exact auxiliaryLaw_spec.2 φ hφ

end CriticalFK.P203
