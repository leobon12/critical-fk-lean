import CriticalFK.P1208Rejoin
import CriticalFK.P1208CI

/-! P1316: scalar conditional characters and the transverse field. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open LQGMetric LQGMetric.MarkovZB
open scoped Classical ENNReal
namespace CriticalFK.P1316
open S10 P1180 P1208

/-- The scalar character identity, tested against every event in the transverse record. -/
def ScalarChars {Ω : Type} (J : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (c : ℝ → ℂ) (E : Set Ω) : Prop :=
  ∀ B, MeasurableSet[J] B → ∀ t : ℝ,
    ∫ ω in B, E.indicator (fun _ => (1 : ℂ)) ω * cis (t * X ω) ∂P =
      c t * ∫ ω in B, E.indicator (fun _ => (1 : ℂ)) ω ∂P

/-- All field coordinates orthogonal to one Cameron--Martin direction. -/
@[reducible] def transverse {Ω : Type} (K : Ω → PlaneField) (θ : Dir) : MeasurableSpace Ω :=
  ⨆ φ : {φ : PlaneTest // ∫ z, φ z * θ.1 z = 0},
    MeasurableSpace.comap (fun ω => K ω φ.1) inferInstance

theorem transverse_le {Ω : Type} [mΩ : MeasurableSpace Ω] {K : Ω → PlaneField}
    (hK : Measurable K) (θ : Dir) : transverse K θ ≤ mΩ := by
  refine iSup_le fun φ => ?_
  exact ((measurable_distOn_apply φ.1).comp hK).comap_le


end CriticalFK.P1316
