import CriticalFK.P46Sampling
import CriticalFK.P02ACBridge
import CriticalFK.P54Consequences

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P46
open ST2 S02

theorem stateAndFiniteMarks_map_fst (n : ℕ) :
    (stateAndFiniteMarks n).map Prod.fst = (Pcrit : Measure State) := by
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply measurable_fst hA, stateAndFiniteMarks,
    Measure.bind_apply (measurable_fst hA) (measurable_finiteSampleKernel n).aemeasurable]
  have he (s : State) :
      S01.sampleKernel n (fun s : State => (s.2 : Measure Sphere)) s
        (Prod.fst ⁻¹' A) = A.indicator (fun _ => (1 : ℝ≥0∞)) s := by
    rw [S01.sampleKernel, Measure.map_apply measurable_prodMk_left (measurable_fst hA)]
    by_cases hs : s ∈ A
    · have hp : (fun p : Fin n → Sphere => (s, p)) ⁻¹' (Prod.fst ⁻¹' A) = univ :=
        by ext p; simp [hs]
      simp [hp, hs]
    · have hp : (fun p : Fin n → Sphere => (s, p)) ⁻¹' (Prod.fst ⁻¹' A) = ∅ :=
        by ext p; simp [hs]
      simp [hp, hs]
  simp_rw [he]
  rw [lintegral_indicator hA]
  simp

theorem sampledPlane_locallyAC (h10 : S02.L2_10) (h9 : S01.P2_9) :
    P02.LocallyAC S01.sampledPlaneWindow (Pcrit : Measure State)
      (fun s => restrictField S01.sampledPlaneWindow (localField 2 s.1)) :=
  (h10.1 _ _ _ (P54.measurable_stateField _)).mp h9.1

/-- The event is simultaneous over all subwindows before samples are appended. -/
theorem finiteMarks_simultaneous_pasting
    (h10 : S02.L2_10) (h9 : S01.P2_9)
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D) (n : ℕ) :
    ∀ᵐ sp ∂stateAndFiniteMarks n,
      ∀ V : Window, V ≤ S01.sampledPlaneWindow → ∀ x y : V,
        localMetric ξ D V (restrictField V (localField 2 sp.1.1)) (x, y) =
          P02.chainDistance (localMetric ξ D) (restrictField V (localField 2 sp.1.1)) x y := by
  have hp := (h10.2 ξ D hD).1.simultaneous_pasting
    (Pcrit : Measure State) S01.sampledPlaneWindow
    (fun s => restrictField S01.sampledPlaneWindow (localField 2 s.1))
    (sampledPlane_locallyAC h10 h9)
  have he : ∀ᵐ s ∂(Pcrit : Measure State),
      ∀ V : Window, V ≤ S01.sampledPlaneWindow → ∀ x y : V,
        localMetric ξ D V (restrictField V (localField 2 s.1)) (x, y) =
          P02.chainDistance (localMetric ξ D) (restrictField V (localField 2 s.1)) x y := by
    filter_upwards [hp] with s hs V hV x y
    simpa only [P02.restrictField_restrict hV le_top] using hs V hV x y
  rw [← stateAndFiniteMarks_map_fst n] at he
  exact ae_of_ae_map measurable_fst.aemeasurable he

end CriticalFK.P46
