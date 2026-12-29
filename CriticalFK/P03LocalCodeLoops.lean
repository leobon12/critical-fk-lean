import CriticalFK.P03CodeLoops
import CriticalFK.P03FieldLift
import Mathlib.Topology.Compactness.Lindelof

/-! One conull event gives short separating loops at all points of a local
metric whose field law is locally absolutely continuous modulo constants. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P03

theorem code_loops_locallyAC
    (ξ : Ioi (0 : ℝ)) (D : P02.DGMetric) (hD : P02.IsCriticalDG ξ D)
    (M : P02.MetricRule) (hM : P02.LocalMetricSystem ξ D M)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Window) (h : Ω → Fld U) (hh : P02.LocallyAC U P h) :
    ∀ᵐ ω ∂P, CodeShortLoops (M U (h ω)) := by
  choose r hr hsub μ hprob hg hac using fun x : U => hh.2 x x.2
  let W (x : U) := P02.disk x (r x)
  have hWU (x : U) : W x ≤ U := Metric.ball_subset_closedBall.trans (hsub x)
  have he (x : U) : ∀ᵐ ω ∂P,
      P02.IsLocalLengthMetric (M (W x) (restrictField (W x) (h ω))) ∧
      CodeShortLoops (M (W x) (restrictField (W x) (h ω))) := by
    letI := hprob x
    obtain ⟨ρ, hρ⟩ := Lib.N25_2Pin.exists_mass_one (V := W x)
      ⟨x, Metric.mem_ball_self (hr x)⟩
    apply universal_reference_transfer_map ρ hρ P _
      ((Lib.N2_3R.measurable_restrictField (hWU x)).comp hh.1)
      (μ x) (hg x) (hac x)
      (fun η => P02.IsLocalLengthMetric (M (W x) η) ∧ CodeShortLoops (M (W x) η))
    intro Q _ g hg'
    exact (hM.local_length Q (W x) _ (P02.locallyAC_wholePlane Q g hg' (W x))).and
      (code_loops_reference ξ D hD M hM Q g hg' (W x))
  have hcover : (U : Set ℂ) ⊆ ⋃ x : U, (W x : Set ℂ) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr ⟨x, hx⟩)⟩
  obtain ⟨J, hJ, hc⟩ := (HereditarilyLindelofSpace.isLindelof (U : Set ℂ)).elim_countable_subcover
    (fun x : U => (W x : Set ℂ)) (fun x => (W x).isOpen) hcover
  letI : Countable J := hJ.to_subtype
  have hrestr (x : J) := hM.restriction P U (W x.1) (hWU x.1) h hh
  filter_upwards [ae_all_iff.mpr (fun j : J => he j.1), ae_all_iff.mpr hrestr]
    with ω hω hR
  intro hd p
  obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.mp (hc p.2)
  let q : W j := ⟨p.1, hpj⟩
  have hq : includeWindow (hWU j) q = p := Subtype.ext rfl
  rw [← hq]
  apply (internal_code_loops_iff (hWU j) _ hd _ (hω ⟨j, hj⟩).1 _ q).mpr
  · exact (hω ⟨j, hj⟩).2 (hω ⟨j, hj⟩).1 q
  · intro x y
    exact hR ⟨j, hj⟩ x y

end CriticalFK.P03
