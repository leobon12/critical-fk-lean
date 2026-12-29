import CriticalFK.P03LocalCodeLoops
import CriticalFK.P03RegularMetric
import CriticalFK.P03Removal

/-! Finite-point removal for continuous local metric codes, including a single
conull event for every finite set of regular points. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open LQGMetric.MetricGeometry
open scoped ENNReal
namespace CriticalFK.P03

theorem code_finite_removal {U : Window} (hU : IsConnected (U : Set ℂ))
    (d : P02.Distance U) (hd : P02.IsLocalLengthMetric d)
    (hl : CodeShortLoops d) (F : Set U) (hF : F.Finite)
    {x y : U} (hx : x ∉ F) (hy : y ∉ F) :
    P02.internalDistance d Fᶜ x y = d (x, y) := by
  letI := finiteLocalMetric d hd (hd.finite hU)
  rw [P02.internalDistance_eq_library d hd]
  exact finite_removal (finiteLocalMetric_length d hd (hd.finite hU)) F hF
    (fun p _ => hl hd p) hx hy

theorem code_finite_removal_locallyAC
    (ξ : Ioi (0 : ℝ)) (D : P02.DGMetric) (hD : P02.IsCriticalDG ξ D)
    (M : P02.MetricRule) (hM : P02.LocalMetricSystem ξ D M)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Window) (hU : IsConnected (U : Set ℂ))
    (h : Ω → Fld U) (hh : P02.LocallyAC U P h) :
    ∀ᵐ ω ∂P, ∀ F : Set U, F.Finite → ∀ x y : U,
      x ∉ F → y ∉ F →
      P02.internalDistance (M U (h ω)) Fᶜ x y = M U (h ω) (x, y) := by
  filter_upwards [hM.local_length P U h hh,
    code_loops_locallyAC ξ D hD M hM P U h hh] with ω hd hl
  exact fun F hF x y hx hy => code_finite_removal hU _ hd hl F hF hx hy

end CriticalFK.P03
