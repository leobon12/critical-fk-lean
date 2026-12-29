import CriticalFK.P46NormalizeSamples

/-! Every ordered injective choice of three tracked points has the sphere law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P46
open S01 S02 ST2

theorem rawSampleLaw_distinct (h6 : S01.P2_6) (h9 : S01.P2_9) (n : ℕ) :
    ∀ᵐ x ∂rawSampleLaw (3 + n), Function.Injective x.2 := by
  have hp : ∀ᵐ x ∂rawSampleLaw (3 + n),
      DistinctMarks (fun j => x.2 (Fin.castAdd n j)) := by
    have h := h6.2.2.2.1.mono (fun _ hx => hx.1)
    rw [← rawSampleLaw_three h6,
      ← rawSampleLaw_subtuple (Fin.castAdd n) (Fin.castAdd_injective 3 n)] at h
    exact ae_of_ae_map
      (measurable_fst.prodMk (Measurable.of_eval fun j =>
        (measurable_pi_apply (Fin.castAdd n j)).comp measurable_snd)).aemeasurable h
  have hd := stateAndFiniteMarks_distinct h9 n
  rw [← normalizeSamples_law h6 n] at hd
  filter_upwards [hp, ae_of_ae_map (measurable_normalizeSamples n).aemeasurable hd]
    with x hx hxd
  intro i j hij
  apply hxd
  rw [normalizeSamples_tracked x hx, normalizeSamples_tracked x hx, hij]

def sampledState {n : ℕ} (t : Fin 3 → Fin (3 + n))
    (sp : State × (Fin n → Sphere)) : State :=
  resampledState sp.1 (fun j => trackedPoint sp.2 (t j))

theorem measurable_sampledState {n : ℕ} (t : Fin 3 → Fin (3 + n)) :
    Measurable (sampledState t) :=
  measurable_resampledState.comp (measurable_fst.prodMk (Measurable.of_eval fun j =>
    (measurable_trackedPoint (t j)).comp measurable_snd))

theorem normalizeSamples_state {n : ℕ}
    (x : ShapeSample × (Fin (3 + n) → Sphere)) (hx : Function.Injective x.2)
    (t : Fin 3 → Fin (3 + n)) (ht : Function.Injective t) :
    sampledState t (normalizeSamples n x) = rawMarkedState t x := by
  apply Prod.ext
  · exact normalizeSamples_field x hx t ht
  · apply Subtype.ext
    change ((resampledState (normalizeSamples n x).1
      (fun j => trackedPoint (normalizeSamples n x).2 (t j))).2 : Measure Sphere) =
        ((rawMarkedState t x).2 : Measure Sphere)
    rw [P49.resampledState_area]
    change ((resampledState (criticalCylinderState x.1)
      (fun j => x.2 (Fin.castAdd n j))).2 : Measure Sphere).map
        (sampledChart (normalizeSamples n x).2 t).symm =
          ((resampledState (criticalCylinderState x.1) (fun j => x.2 (t j))).2 : Measure Sphere)
    rw [P49.resampledState_area, P49.resampledState_area,
      Measure.map_map (sampledChart (normalizeSamples n x).2 t).symm.continuous.measurable
        (normalizingMap (fun j => x.2 (Fin.castAdd n j))).symm.continuous.measurable,
      ← normalizeSamples_chart x hx t ht]
    rfl

theorem sampledState_law (h6 : S01.P2_6) (h9 : S01.P2_9) {n : ℕ}
    (t : Fin 3 → Fin (3 + n)) (ht : Function.Injective t) :
    (stateAndFiniteMarks n).map (sampledState t) = (Pcrit : Measure State) := by
  rw [← normalizeSamples_law h6 n,
    Measure.map_map (measurable_sampledState t) (measurable_normalizeSamples n)]
  calc
    _ = (rawSampleLaw (3 + n)).map (rawMarkedState t) := by
      apply Measure.map_congr
      filter_upwards [rawSampleLaw_distinct h6 h9 n] with x hx
      exact normalizeSamples_state x hx t ht
    _ = _ := rawMarkedState_law h6 t ht

theorem sampledState_ae (h6 : S01.P2_6) (h9 : S01.P2_9) {n : ℕ}
    (t : Fin 3 → Fin (3 + n)) (ht : Function.Injective t) {E : State → Prop}
    (hE : ∀ᵐ s ∂(Pcrit : Measure State), E s) :
    ∀ᵐ sp ∂stateAndFiniteMarks n, E (sampledState t sp) := by
  rw [← sampledState_law h6 h9 t ht] at hE
  exact ae_of_ae_map (measurable_sampledState t).aemeasurable hE

theorem all_sampledState_ae (h6 : S01.P2_6) (h9 : S01.P2_9) (n : ℕ)
    {E : State → Prop} (hE : ∀ᵐ s ∂(Pcrit : Measure State), E s) :
    ∀ᵐ sp ∂stateAndFiniteMarks n, ∀ t : Fin 3 → Fin (3 + n),
      Function.Injective t → E (sampledState t sp) :=
  ae_all_iff.mpr fun t => ae_all_iff.mpr fun ht => sampledState_ae h6 h9 t ht hE

end CriticalFK.P46
