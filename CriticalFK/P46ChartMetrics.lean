import CriticalFK.P46ChartLaws
import CriticalFK.P02ConformalFields

/-! Simultaneous local length and internalization in every sampled chart. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P46
open S01 S02 ST2 P02

def sampledField {n : ℕ} (t : Fin 3 → Fin (3 + n))
    (sp : State × (Fin n → Sphere)) : Fld sampledPlaneWindow :=
  restrictField sampledPlaneWindow (localField 2 (sampledState t sp).1)

theorem sampledField_locallyAC
    (h6 : S01.P2_6) (h9 : S01.P2_9) (h10 : S02.L2_10) {n : ℕ}
    (t : Fin 3 → Fin (3 + n)) (ht : Function.Injective t) :
    LocallyAC sampledPlaneWindow (stateAndFiniteMarks n) (sampledField t) :=
  locallyAC_comp (Pcrit : Measure State) (stateAndFiniteMarks n) (sampledState t)
    ⟨measurable_sampledState t, sampledState_law h6 h9 t ht⟩ _ _
    (sampledPlane_locallyAC h10 h9)

theorem all_sampled_internalization
    (h6 : S01.P2_6) (h9 : S01.P2_9) (h10 : S02.L2_10)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D) (n : ℕ) :
    ∀ᵐ sp ∂stateAndFiniteMarks n, ∀ t : Fin 3 → Fin (3 + n),
      Function.Injective t →
      IsLocalLengthMetric (localMetric ξ D sampledPlaneWindow (sampledField t sp)) ∧
      ∀ V : Window, ∀ hVU : V ≤ sampledPlaneWindow, ∀ x y : V,
        localMetric ξ D V (restrictField V (localField 2
          (recoordinate 2 sp.1.1 (sampledChart sp.2 t)))) (x, y) =
          P02.internalDistance (localMetric ξ D sampledPlaneWindow (sampledField t sp))
            {z | z.1 ∈ points V} (windowInclusion hVU x) (windowInclusion hVU y) := by
  have he := simultaneous_internalization ξ D (localMetric ξ D) (h10.2 ξ D hD).1
    (Pcrit : Measure State) sampledPlaneWindow
    (fun s => restrictField sampledPlaneWindow (localField 2 s.1))
    (sampledPlane_locallyAC h10 h9)
  filter_upwards [all_sampledState_ae h6 h9 n he] with sp hsp
  intro t ht
  refine ⟨(hsp t ht).1, fun V hVU x y => ?_⟩
  simpa only [P02.restrictField_restrict hVU le_top, sampledField, sampledState,
    resampledState, sampledChart] using (hsp t ht).2 V hVU x y

/-- Avoidance of all tracked marks implies avoidance of the three chart marks. -/
theorem sampledChart_window {n : ℕ} (p : Fin n → Sphere)
    (hp : Function.Injective (trackedPoint p))
    (t : Fin 3 → Fin (3 + n)) (ht : Function.Injective t)
    (U : Window)
    (hU : (sampledChart p t ∘ pt) '' closure (U : Set ℂ) ⊆
      (range (trackedPoint p))ᶜ) : U ≤ sampledPlaneWindow := by
  intro z hz
  have ha := hU ⟨z, subset_closure hz, rfl⟩
  have hs := (normalizingMap_spec (hp.comp ht)).2
  have ho : IsOpen ({0, 1} : Set ℂ)ᶜ := (Set.toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl
  change z ∈ interior ({0, 1} : Set ℂ)ᶜ
  rw [ho.interior_eq]
  intro he
  rcases mem_insert_iff.mp he with rfl | he
  · apply ha
    refine ⟨t 0, ?_⟩
    exact (hs 0).symm
  · have he' : z = 1 := mem_singleton_iff.mp he
    subst z
    apply ha
    refine ⟨t 1, ?_⟩
    exact (hs 1).symm

end CriticalFK.P46
