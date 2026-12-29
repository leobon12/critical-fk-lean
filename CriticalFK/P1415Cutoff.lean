import CriticalFK.P1415Law
import CriticalFK.P372Prob

/-! P1415. The reference metric has one law in all ordinary extractions, so a positive distance cutoff over a compact
set of pairs off the diagonal can be chosen before the sample space. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1415
open I01

variable {Ω Ω₁ : Type} [MeasurableSpace Ω] [MeasurableSpace Ω₁]

/-- The metric of a normalized limit. -/
def targetMetric (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (m : MarkedTarget) : P02.Distance prototypeChart.1 :=
  S02.localMetric ξ D prototypeChart.1 (restrictField prototypeChart.1 (shift (ST2.localField 2 m.1.1.1) m.2.2))

theorem metric_eq (x : OrdinaryData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (ω : Ω) :
    x.metric ξ D ω = targetMetric ξ D (target x ω) := by
  simp [OrdinaryData.metric, OrdinaryData.field, OrdinaryData.state, targetMetric, target, markedTarget, gaugeTarget]

theorem targetMetric_measurable {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) :
    Measurable (targetMetric ξ D) := by
  have h0 : Measurable fun m : MarkedTarget => m.1.1.1 :=
    continuous_fst.measurable.comp (measurable_fst.comp measurable_fst)
  have h1 : Measurable fun m : MarkedTarget => ST2.localField 2 m.1.1.1 := (P11.measurable_localField 2).comp h0
  have h2 : Measurable fun m : MarkedTarget => m.2.2 := measurable_snd.comp measurable_snd
  have h3 : Measurable fun m : MarkedTarget => shift (ST2.localField 2 m.1.1.1) m.2.2 :=
    P02.measurable_shift.comp (h1.prodMk h2)
  exact ((P02.L2_10_of.2 ξ D hD).1.measurable _).comp ((Lib.N2_3R.measurable_restrictField le_top).comp h3)

/-- The metric keeps the pairs in P at distance at least c. -/
def Apart (P : Set (prototypeChart.1 × prototypeChart.1)) (c : ℝ) : Set (P02.Distance prototypeChart.1) :=
  {d | ∀ p ∈ P, ENNReal.ofReal c ≤ d p}

theorem apart_measurable (P : Set (prototypeChart.1 × prototypeChart.1)) (c : ℝ) : MeasurableSet (Apart P c) := by
  have h : Apart P c = ⋂ p ∈ P, {d | ENNReal.ofReal c ≤ d p} := by ext d; simp [Apart]
  rw [h]
  exact (isClosed_biInter fun p _ => isClosed_le continuous_const (continuous_eval_const p)).measurableSet

theorem apart_prob_eq (hc : I01.OrdinarySurfaceCompanion) {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric}
    (hD : ST2.IsCriticalDG ξ D) {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) {x' : OrdinaryData Ω₁}
    (hx' : IsOrdinaryExtraction x') (P : Set (prototypeChart.1 × prototypeChart.1)) (c : ℝ) :
    x.law {ω | x.metric ξ D ω ∈ Apart P c} = x'.law {ω | x'.metric ξ D ω ∈ Apart P c} := by
  have hm := targetMetric_measurable hD (apart_measurable P c)
  have h := congrArg (fun m => m (targetMetric ξ D ⁻¹' Apart P c)) (target_law_eq hc hx hx')
  rw [Measure.map_apply (target_measurable hx) hm, Measure.map_apply (target_measurable hx') hm] at h
  simp only [metric_eq]
  exact h

/-- One positive cutoff for all extractions: outside probability η the pairs of the compact set P, which do not
meet the diagonal, have distance at least a. -/
theorem exists_cutoff (hc : I01.OrdinarySurfaceCompanion) (hi : I01.OrdinaryExtractionInput) {ξ : Ioi (0 : ℝ)}
    {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) {P : Set (prototypeChart.1 × prototypeChart.1)}
    (hP : IsCompact P) (hne : ∀ p ∈ P, p.1 ≠ p.2) {η : ℝ} (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (z : OrdinaryExtractions Ω),
      1 - z.val.law {ω | z.val.metric ξ D ω ∈ Apart P a} ≤ ENNReal.ofReal η := by
  by_cases h0 : ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀), Nonempty (OrdinaryExtractions Ω₀)
  · obtain ⟨Ω₀, m₀, ⟨z₀⟩⟩ := h0
    obtain ⟨α, q, a, b, -, -, -, -, -, hin⟩ := hi ξ D hD
    obtain ⟨hprob, -, -, -, hreg, -⟩ := hin Ω₀ z₀
    obtain ⟨n, hn⟩ := P372.exists_large (μ := z₀.val.law)
      (A := fun n : ℕ => {ω | z₀.val.metric ξ D ω ∈ Apart P (1 / ((n : ℝ) + 1))})
      (fun m n hmn ω h p hp => (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity)
        (by have := (Nat.cast_le (α := ℝ)).2 hmn; linarith))).trans (h p hp))
      (by filter_upwards [hreg] with ω hω
          exact P372.exists_advance hω.1 hP hne) hη
    refine ⟨1 / ((n : ℝ) + 1), by positivity, fun Ω _ z => ?_⟩
    rw [apart_prob_eq hc hD z.property.1 z₀.property.1]
    exact hn
  · exact ⟨1, one_pos, fun Ω m z => absurd ⟨Ω, m, ⟨z⟩⟩ h0⟩

end CriticalFK.P1415
