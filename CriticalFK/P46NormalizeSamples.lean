import CriticalFK.P46RawSamples
import CriticalFK.P46SampleFunctor

/-! Normalize the first three of the common raw samples and retain the others. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P46
open S01 S02 ST2

def normalizeSamples (n : ℕ) (x : ShapeSample × (Fin (3 + n) → Sphere)) :
    State × (Fin n → Sphere) :=
  (rawMarkedState (Fin.castAdd n) x,
    fun i => (normalizingMap (fun j => x.2 (Fin.castAdd n j))).symm (x.2 (Fin.natAdd 3 i)))

theorem measurable_normalizeSamples (n : ℕ) : Measurable (normalizeSamples n) := by
  apply (measurable_rawMarkedState (Fin.castAdd n)).prodMk
  apply Measurable.of_eval
  intro i
  change Measurable (fun x : ShapeSample × (Fin (3 + n) → Sphere) =>
    (normalizingMap (fun j => x.2 (Fin.castAdd n j))).symm (x.2 (Fin.natAdd 3 i)))
  have hp : Measurable (fun x : ShapeSample × (Fin (3 + n) → Sphere) =>
      fun j : Fin 3 => x.2 (Fin.castAdd n j)) :=
    Measurable.of_eval fun j => (measurable_pi_apply _).comp measurable_snd
  have hz : Measurable (fun x : ShapeSample × (Fin (3 + n) → Sphere) =>
      x.2 (Fin.natAdd 3 i)) := (measurable_pi_apply _).comp measurable_snd
  exact P49.measurable_normalizingMap_inverse.comp (hp.prodMk hz)

theorem normalizeSamples_law (h6 : S01.P2_6) (n : ℕ) :
    (rawSampleLaw (3 + n)).map (normalizeSamples n) = stateAndFiniteMarks n := by
  have he := sampleLaw_functor (rawSampleLaw 3)
    (fun xp : ShapeSample × (Fin 3 → Sphere) => rawArea xp.1)
    (fun s : State => (s.2 : Measure Sphere))
    (measurable_rawArea.comp measurable_fst) P49.state_area_measurable
    (fun _ => inferInstance) (fun s => s.2.prop)
    tripleMarkedState measurable_tripleMarkedState
    (fun xp z => (normalizingMap xp.2).symm z)
    (P49.measurable_normalizingMap_inverse.comp
      (measurable_fst.snd.prodMk measurable_snd))
    (fun x => P49.resampledState_area _ _) n
  have hs := sampleLaw_split shapeLaw rawArea measurable_rawArea
    (fun _ => inferInstance) 3 n
  have hm : Measurable (fun xp : ShapeSample × (Fin (3 + n) → Sphere) =>
      ((xp.1, fun i : Fin 3 => xp.2 (Fin.castAdd n i)),
        fun i : Fin n => xp.2 (Fin.natAdd 3 i))) :=
    (measurable_fst.prodMk (Measurable.of_eval fun i =>
      (measurable_pi_apply _).comp measurable_snd)).prodMk
      (Measurable.of_eval fun i => (measurable_pi_apply _).comp measurable_snd)
  have hF : Measurable (fun xp : (ShapeSample × (Fin 3 → Sphere)) × (Fin n → Sphere) =>
      (tripleMarkedState xp.1, fun i => (normalizingMap xp.1.2).symm (xp.2 i))) :=
    (measurable_tripleMarkedState.comp measurable_fst).prodMk
      (Measurable.of_eval fun i => P49.measurable_normalizingMap_inverse.comp
        (measurable_fst.snd.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  change (rawSampleLaw (3 + n)).map _ =
    (rawSampleLaw 3).bind (sampleKernel n (fun xp => rawArea xp.1)) at hs
  rw [← hs, Measure.map_map hF hm] at he
  rw [rawSampleLaw_three h6] at he
  have hl : tripleSampleLaw.map tripleMarkedState = (Pcrit : Measure State) := h6.2.2.2.2.1
  rw [hl] at he
  exact he

theorem normalizeSamples_tracked {n : ℕ}
    (x : ShapeSample × (Fin (3 + n) → Sphere))
    (hp : DistinctMarks (fun j => x.2 (Fin.castAdd n j))) (i : Fin (3 + n)) :
    trackedPoint (normalizeSamples n x).2 i =
      (normalizingMap (fun j => x.2 (Fin.castAdd n j))).symm (x.2 i) := by
  let p : Fin 3 → Sphere := fun j => x.2 (Fin.castAdd n j)
  by_cases hi : i.val < 3
  · simp only [trackedPoint, dif_pos hi]
    apply (normalizingMap p).injective
    rw [(normalizingMap_spec hp).2]
    change x.2 (Fin.castAdd n ⟨i.val, hi⟩) =
      normalizingMap p ((normalizingMap p).symm (x.2 i))
    rw [Homeomorph.apply_symm_apply]
    congr 1
  · simp only [trackedPoint, dif_neg hi, normalizeSamples]
    congr 1
    apply congrArg x.2
    apply Fin.ext
    dsimp
    omega

theorem normalizeSamples_chart {n : ℕ}
    (x : ShapeSample × (Fin (3 + n) → Sphere)) (hx : Function.Injective x.2)
    (t : Fin 3 → Fin (3 + n)) (ht : Function.Injective t) :
    (sampledChart (normalizeSamples n x).2 t).trans
        (normalizingMap (fun j => x.2 (Fin.castAdd n j))) =
      normalizingMap (fun j => x.2 (t j)) := by
  apply normalizingMap_unique (hx.comp ht) _
    (isMobius_trans _ _ (normalizingMap_mobius _) (normalizingMap_mobius _))
  intro i
  change normalizingMap _ (normalizingMap _ (standardMarks i)) = _
  have hp : DistinctMarks (fun j => trackedPoint (normalizeSamples n x).2 (t j)) := by
    intro i j hij
    simp only [normalizeSamples_tracked x (hx.comp (Fin.castAdd_injective 3 n))] at hij
    exact ht (hx ((normalizingMap _).symm.injective hij))
  rw [(normalizingMap_spec hp).2, normalizeSamples_tracked x (hx.comp (Fin.castAdd_injective 3 n)),
    Homeomorph.apply_symm_apply]
  rfl

theorem normalizeSamples_field {n : ℕ}
    (x : ShapeSample × (Fin (3 + n) → Sphere)) (hx : Function.Injective x.2)
    (t : Fin 3 → Fin (3 + n)) (ht : Function.Injective t) :
    recoordinate 2 (normalizeSamples n x).1.1 (sampledChart (normalizeSamples n x).2 t) =
      (rawMarkedState t x).1 := by
  change recoordinate 2
    (recoordinate 2 (criticalCylinderState x.1).1 (normalizingMap _))
    (sampledChart (normalizeSamples n x).2 t) = _
  rw [recoordinate_comp _ _ (sampledChart (normalizeSamples n x).2 t)
    (normalizingMap_mobius _) (normalizingMap_mobius _),
    normalizeSamples_chart x hx t ht]
  rfl

end CriticalFK.P46
