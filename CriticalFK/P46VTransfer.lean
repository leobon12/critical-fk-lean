import CriticalFK.P03FieldLift
import CriticalFK.P02ACBridge
import CriticalFK.P02ReferenceWeyl
import CriticalFK.P53PinnedLaws
import MoT.S03S2A
import SupercriticalConformalCovariance.Domain.Sample
import Mathlib.Topology.TietzeExtension

/-! Identification of the raw selector on a compact observation window.
The continuous addition is extended before invoking its universal specification. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P46

theorem raw_rule_of_pinned_ac (h10 : S02.L2_10)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Window) (h : Ω → Fld U) (hh : Measurable h)
    (ρ : Test U) (hρ : (∫ z : ℂ, ρ z) = 1)
    (hac : P.map (fun ω => S01.pin ρ (h ω)) ≪ S01.pinnedReference U ρ)
    (F : ℂ → ℝ) (hF : ContinuousOn F (closure (points U))) :
    ∀ᵐ ω ∂P, ST2.dgLocal D U (h ω + regular U F) =
      fun xy => S02.localMetric ξ D U (h ω + regular U F) xy := by
  let f : C(closure (points U), ℝ) := ⟨_, hF.domRestrict⟩
  obtain ⟨g, hg⟩ := f.exists_extension' isClosed_closure.isClosedEmbedding_subtypeVal
  have hreg : regular U g = regular U F := by
    apply MoT.S03S2.reg_congr
    intro z hz
    exact congrFun hg ⟨z, subset_closure hz⟩
  have hpin : S01.PinnedAC (P.map h) U ρ := by
    refine ⟨le_rfl, hρ, ?_⟩
    simpa only [Lib.N21_2.restrictField_self,
      Measure.map_map (P40.measurable_pin ρ) hh, Function.comp_def] using hac
  have hm := (P02.pinnedAC_iff_modulo_law le_rfl ρ hρ (P.map h)).mp hpin
  simp only [Lib.N21_2.restrictField_self] at hm
  rw [Measure.map_map P02.measurable_moduloConstants hh] at hm
  simp only [Lib.N25_2.restrictField_eq le_top] at hm
  have := P53.wholePlane_probability
  apply P03.universal_reference_transfer_map ρ hρ P h hh S01.wholePlaneLaw
    P40.wholePlaneLaw_normalized.1 hm
    (fun k => ST2.dgLocal D U (k + regular U F) =
      fun xy => S02.localMetric ξ D U (k + regular U F) xy)
  intro Q _ k hk
  have hk' := SupercriticalConformalCovariance.Domain.isGFFPlusCont_addFun_of_measurable
    (LQGMetric.GM.isGFFPlusCont_of_isWholePlaneGFF hk)
    (show Measurable (fun _ : LQGMetric.DistC × ℝ => g) from measurable_const)
  simpa only [P02.restrictTo_add_regular, hreg] using
    P03.dgLocal_eq_localMetric_reference h10 ξ D hD Q _ hk' U

end CriticalFK.P46
