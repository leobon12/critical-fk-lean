import CriticalFK.P03ConditionalLift
import CriticalFK.P02LocalTransfer
import CriticalFK.P03LocalVersions
import LQGMetric.Field.StandardBorelRange
import LQGMetric.Papers.DFGPS.L2_17Core2H
import IGBlueprint.Lib.N78_MyeUni

/-! Universal reference statements transfer through modulo-constant absolute
continuity even when the statement itself is not invariant under shifts. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set IGBlueprint
namespace CriticalFK.P03
open SupercriticalLQGUniqueness.Uniqueness.BiLipschitz.OneScale

theorem restrict_shift_centered {U : Window} (ρ : Test U)
    (g : LQGMetric.DistC) (c : ℝ) :
    shift (P02.centered ρ (LQGMetric.restrictTo U g)) c =
      LQGMetric.restrictTo U (LQGMetric.addConst g
        (c - (LQGMetric.restrictTo U g) ρ)) := by
  rw [P02.centered, P02.shift_eq_localShift, P02.shift_eq_localShift,
    localShift_add, localShift_restrictTo]
  congr 2
  ring

theorem field_lift {U : Window} (ρ : Test U) (hρ : (∫ z : ℂ, ρ z) = 1)
    (μ : Measure (Fld U)) [IsProbabilityMeasure μ]
    (ν : Measure LQGMetric.DistC) [IsProbabilityMeasure ν]
    (hν : LQGMetric.IsWholePlaneGFF id ν)
    (hac : μ.map (P02.moduloConstants U) ≪
      ν.map (P02.moduloConstants U ∘ LQGMetric.restrictTo U)) :
    ∃ Q : Measure (LQGMetric.DistC × ℝ), IsProbabilityMeasure Q ∧
      ∃ g : LQGMetric.DistC × ℝ → LQGMetric.DistC,
        LQGMetric.IsWholePlaneGFF g Q ∧
          μ ≪ Q.map (LQGMetric.restrictTo U ∘ g) := by
  have hr := LQGMetric.measurable_restrictTo U
  have hac' : μ.map (P02.moduloConstants U) ≪
      (ν.map (LQGMetric.restrictTo U)).map (P02.moduloConstants U) := by
    rwa [Measure.map_map P02.measurable_moduloConstants hr]
  have hc := P02.centered_law_absolutelyContinuous ρ hρ μ
    (ν.map (LQGMetric.restrictTo U)) hac'
  rw [Measure.map_map (P02.measurable_centered ρ) hr] at hc
  obtain ⟨Q, hQ, hfst, hdom⟩ := conditional_lift μ ν
    (P02.centered ρ) (P02.measurable_centered ρ)
    (P02.centered ρ ∘ LQGMetric.restrictTo U) ((P02.measurable_centered ρ).comp hr)
    (fun h => h ρ) (LQGMetric.measurable_distOn_apply ρ)
    (fun p : Fld U × ℝ => shift p.1 p.2) P02.measurable_shift
    (P02.shift_centered ρ) hc
  letI : IsProbabilityMeasure Q := hQ
  have hg₀ : LQGMetric.IsWholePlaneGFF (Prod.fst : LQGMetric.DistC × ℝ → _) Q := by
    apply LQGMetric.DFGPS.L217.isWholePlaneGFF_of_map_eq measurable_fst hν
    simpa only [Measure.fst, Measure.map_id] using hfst
  let c : LQGMetric.DistC × ℝ → ℝ :=
    fun p => p.2 - (LQGMetric.restrictTo U p.1) ρ
  have hm : Measurable c := measurable_snd.sub
    ((LQGMetric.measurable_distOn_apply ρ).comp (hr.comp measurable_fst))
  refine ⟨Q, hQ, fun p => LQGMetric.addConst p.1 (c p), hg₀.addConst hm, ?_⟩
  convert hdom using 1
  congr 1
  funext p
  exact (restrict_shift_centered ρ p.1 p.2).symm

/-- No measurability assumption is made on E. The standard Borel source
allows its full-measure witness to be pushed through the field map. -/
theorem universal_reference_transfer {U : Window} (ρ : Test U)
    (hρ : (∫ z : ℂ, ρ z) = 1)
    (μ : Measure (Fld U)) [IsProbabilityMeasure μ]
    (ν : Measure LQGMetric.DistC) [IsProbabilityMeasure ν]
    (hν : LQGMetric.IsWholePlaneGFF id ν)
    (hac : μ.map (P02.moduloConstants U) ≪
      ν.map (P02.moduloConstants U ∘ LQGMetric.restrictTo U))
    (E : Fld U → Prop)
    (hE : ∀ (Q : Measure (LQGMetric.DistC × ℝ)) [IsProbabilityMeasure Q]
      (g : LQGMetric.DistC × ℝ → LQGMetric.DistC),
        LQGMetric.IsWholePlaneGFF g Q → ∀ᵐ p ∂Q, E (LQGMetric.restrictTo U (g p))) :
    ∀ᵐ h ∂μ, E h := by
  obtain ⟨Q, hQ, g, hg, hdom⟩ := field_lift ρ hρ μ ν hν hac
  letI : IsProbabilityMeasure Q := hQ
  apply hdom.ae_le
  exact Lib.N78_Mye.ae_map_of_ae Q (LQGMetric.restrictTo U ∘ g)
    ((LQGMetric.measurable_restrictTo U).comp hg.measurable) E (hE Q g hg)

theorem dgLocal_eq_localMetric_of_moduloAC (h10 : S02.L2_10)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D)
    (U : Window) (ρ : Test U) (hρ : (∫ z : ℂ, ρ z) = 1)
    (μ : Measure (Fld U)) [IsProbabilityMeasure μ]
    (ν : Measure LQGMetric.DistC) [IsProbabilityMeasure ν]
    (hν : LQGMetric.IsWholePlaneGFF id ν)
    (hac : μ.map (P02.moduloConstants U) ≪
      ν.map (P02.moduloConstants U ∘ LQGMetric.restrictTo U)) :
    ∀ᵐ h ∂μ, ST2.dgLocal D U h = fun xy => S02.localMetric ξ D U h xy := by
  apply universal_reference_transfer ρ hρ μ ν hν hac
  intro Q _ g hg
  exact dgLocal_eq_localMetric_reference h10 ξ D hD Q g
    (LQGMetric.GM.isGFFPlusCont_of_isWholePlaneGFF hg) U

theorem universal_reference_transfer_map {U : Window} (ρ : Test U)
    (hρ : (∫ z : ℂ, ρ z) = 1)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld U) (hh : Measurable h)
    (ν : Measure LQGMetric.DistC) [IsProbabilityMeasure ν]
    (hν : LQGMetric.IsWholePlaneGFF id ν)
    (hac : P.map (P02.moduloConstants U ∘ h) ≪
      ν.map (P02.moduloConstants U ∘ LQGMetric.restrictTo U))
    (E : Fld U → Prop)
    (hE : ∀ (Q : Measure (LQGMetric.DistC × ℝ)) [IsProbabilityMeasure Q]
      (g : LQGMetric.DistC × ℝ → LQGMetric.DistC),
        LQGMetric.IsWholePlaneGFF g Q → ∀ᵐ p ∂Q, E (LQGMetric.restrictTo U (g p))) :
    ∀ᵐ ω ∂P, E (h ω) := by
  apply ae_of_ae_map hh.aemeasurable
  apply universal_reference_transfer ρ hρ (P.map h) ν hν _ E hE
  rwa [Measure.map_map P02.measurable_moduloConstants hh]

end CriticalFK.P03
