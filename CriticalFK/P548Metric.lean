import CriticalFK.P546Chart
import CriticalFK.P548Rigid

/-! P548: the metric of an ordinary extraction in a chart inside the plane without 0 and 1 is the internal metric of
the one in the prototype chart. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P548
open I01

/-- Local metrics of a field with a constant added. -/
theorem localMetric_shift {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) (U : Window) (h : Fld U)
    (c : ℝ) : S02.localMetric ξ D U (shift h c) =
      P02.mulDistance (ENNReal.ofReal (Real.exp ((ξ : ℝ) * c))) ENNReal.ofReal_ne_top (S02.localMetric ξ D U h) := by
  ext q
  obtain ⟨a, b⟩ := q
  exact (P02.L2_10_of.2 ξ D hD).1.homogeneous U h c a b

theorem ordinary_metric (h9 : S01.P2_9) {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) {Ω : Type}
    [MeasurableSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) {O : Window}
    (hO : (O : Set ℂ) ⊆ prototypeChart.1) :
    ∀ᵐ ω ∂x.law, P02.IsLocalLengthMetric (x.metric ξ D ω) ∧ ∀ a b : O,
      P02.internalDistance (x.metric ξ D ω) {z | z.1 ∈ (O : Set ℂ)} ⟨a, hO a.2⟩ ⟨b, hO b.2⟩ =
        S02.localMetric ξ D O (restrictField O (x.field ω)) (a, b) := by
  have h := (P02.L2_10_of.2 ξ D hD).1.restriction (ST2.Pcrit : Measure ST2.State) S01.sampledPlaneWindow O hO
    (fun s => restrictField S01.sampledPlaneWindow (ST2.localField 2 s.1)) (P46.sampledPlane_locallyAC P02.L2_10_of h9)
  filter_upwards [P546.length_metric h9 hx hD, P546.state_ae hx h] with ω h1 h2
  refine ⟨h1, fun a b => ?_⟩
  have h3 := h2 a b
  have hO' : O ≤ S01.sampledPlaneWindow := hO
  rw [P02.restrictField_restrict hO' le_top] at h3
  have e1 : x.metric ξ D ω = P02.mulDistance (ENNReal.ofReal (Real.exp ((ξ : ℝ) * x.height ω))) ENNReal.ofReal_ne_top
      (S02.localMetric ξ D S01.sampledPlaneWindow (restrictField S01.sampledPlaneWindow (ST2.localField 2 (x.state ω).1))) := by
    rw [← localMetric_shift hD, ← P02.restrictField_shift_general le_top]; rfl
  have e2 : S02.localMetric ξ D O (restrictField O (x.field ω)) =
      P02.mulDistance (ENNReal.ofReal (Real.exp ((ξ : ℝ) * x.height ω))) ENNReal.ofReal_ne_top
        (S02.localMetric ξ D O (restrictField O (ST2.localField 2 (x.state ω).1))) := by
    rw [← localMetric_shift hD, ← P02.restrictField_shift_general le_top]; rfl
  rw [e1, e2]
  refine (P02.internalDistance_mulDistance _ _ (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' _ _ _ _).trans ?_
  exact congrArg _ h3

end CriticalFK.P548
