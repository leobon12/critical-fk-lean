import CriticalFK.P474ListEndpoints

/-! Survival and symmetric target collars on a common quantum-time prefix. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S05 S07

theorem unseparated_of_collar {γ : ℝ} {d : MarkedD} {g : Geometry}
    (hd : P112.Marks d) (hg : P100.Fair g) {y : ℂ} {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < duration γ d g)
    (hy : targetCollar (targetComponent d g (completeAt γ d g t)) y) :
    Unseparated (cutReadout γ (d, g)) y t := by
  let s := completeAt γ d g t
  have hT := P112.target_spec hd hg.1 s
  have hη : ‖P103.pathTo d hg.1 s 0‖ = 1 := by
    change ‖parentTrace d g ((0 : ℝ≥0) * s)‖ = 1
    simpa only [zero_mul] using P112.trace_zero hd hg.1 hg.2
  have hC := P112.comp_chart (P103.pathTo d hg.1 s) hη
    (by simpa only [P103.range_pathTo, complementAt] using hT.1)
  refine ⟨stateAt γ d g s, ?_, ?_⟩
  · change (if (t : ℝ≥0∞) < duration γ d g then
      some (stateAt γ d g (completeAt γ d g t)) else none) = _
    exact ite_eq_left ht
  · change targetCollar (componentChart (targetComponent d g s) '' Metric.ball 0 1) y
    rw [hC.bij.image_eq]
    exact hy

theorem ClockPrefix.other_lifetime {d e : MarkedD} {g h : Geometry}
    {s : ℝ≥0} {φ : ℝ≥0 → ℝ≥0} (hp : ClockPrefix d e g h s φ)
    (γ : ℝ) {t : ℝ≥0} (ht : (t : ℝ) < S05.quantumClock γ d g s) :
    (t : ℝ≥0∞) < duration γ e h := by
  apply lt_iSup_iff.2
  refine ⟨φ s, ?_⟩
  rw [← hp.quantumClock γ]
  change (t : ℝ≥0∞) < ENNReal.ofReal _
  rw [ENNReal.ofReal, ENNReal.coe_lt_coe]
  exact Real.lt_toNNReal_iff_coe_lt.2 ht

theorem list_survival (ht : S44.Q13_target) (htr : S44.Q13_transport)
    {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    (hu : ∀ᵐ u ∂μ, ∀ n, u n ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ w ∂μ.prod (signedInputLaw z c), ∀ i j,
      let b := S44.branchInField (freshMarked w.2.1.1 (w.1 i)) c w.2.2
      let b' := S44.branchInField (freshMarked w.2.1.1 (w.1 j)) c w.2.2
      ∀ H : ℝ≥0, (H : ℝ≥0∞) < b.exploration.lifetime →
        Unseparated b b'.parent.target H →
        (H : ℝ≥0∞) < b'.exploration.lifetime ∧
          Unseparated b' b.parent.target H := by
  filter_upwards [clock_on_random_list ht htr hz c μ hu,
    list_regular htr hz c μ hu] with w hw hr
  intro i j
  dsimp only
  intro H hH hU
  have hcollar := collar_of_unseparated (hr i).1 (hr i).2 hU
  obtain ⟨s, φ, hs, hp⟩ := clockPrefix_beyond
    (fun s hs => by
      obtain ⟨_, _, φ, _, hp⟩ := hw i j s hs
      exact ⟨φ, hp⟩) hH hcollar
  have he := hp.other_lifetime 2 hs
  refine ⟨he, unseparated_of_collar (hr j).1 (hr j).2 he ?_⟩
  apply (congrArg (fun U => targetCollar U (freshMarked w.2.1.1 (w.1 i)).2)
    (hp.target_complete 2 hs)).mp
  exact (P112.target_spec (hr i).1 (hr i).2.1 _).2

end CriticalFK.P474
