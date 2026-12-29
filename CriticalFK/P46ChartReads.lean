import CriticalFK.P46CoordinateGroup
import CriticalFK.P49NormalizeMeasurable

/-! The chart selector and its action are Borel also at degenerate triples. -/
noncomputable section
open MeasureTheory Set Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P46
open ST2

theorem coefficientMap_triple_all (p : Fin 3 → Sphere) :
    coefficientMap (tripleCoefficients p) = normalizingMap p := by
  by_cases hp : DistinctMarks p
  · exact coefficientMap_triple hp
  · rw [P48.normalizingMap_of_not_distinct hp]
    ext z
    rw [coefficientMap_values]
    simp only [tripleCoefficients, dif_neg hp]
    induction z using OnePoint.rec with
    | infty => simp [P10.frac, pole]
    | coe z => simp [P10.frac, pt]

theorem normalizingMap_mobius (p : Fin 3 → Sphere) : IsMobius (normalizingMap p) := by
  rw [← coefficientMap_triple_all]
  exact coefficientMap_mobius _

theorem measurable_normalizing_recoordinate :
    Measurable (fun x : HMinusOne × (Fin 3 → Sphere) =>
      recoordinate 2 x.1 (normalizingMap x.2)) := by
  have he : MoT.Q 2 = 2 := by norm_num [MoT.Q, QuantumZipper.Qc]
  have hm := (measurable_coefficient_recoordinate 2).comp
    (measurable_fst.prodMk (measurable_tripleCoefficients.comp measurable_snd))
  convert hm using 1
  funext x
  change recoordinate 2 x.1 (normalizingMap x.2) =
    recoordinate (MoT.Q 2) x.1 (coefficientMap (tripleCoefficients x.2))
  rw [he, coefficientMap_triple_all]

theorem isMobius_id : IsMobius (Homeomorph.refl Sphere) := by
  refine ⟨1, 0, 0, 1, by norm_num, ?_⟩
  intro z
  induction z using OnePoint.rec with
  | infty => simp [fractional, pole]
  | coe z => simp [fractional, pt]

theorem recoordinate_id (H : HMinusOne) :
    recoordinate 2 H (Homeomorph.refl Sphere) = H := by
  apply P11.localField_injective 2
  have he := recoordinate_chg H (Homeomorph.refl Sphere) isMobius_id
    (MoT.S03S2.conf_incl (U := (⊤ : Window)) le_rfl) (fun _ _ => rfl)
  simpa only [MoT.chg_id, Lib.N21_2.restrictField_self] using he

theorem normalizingMap_comp (f : Sphere ≃ₜ Sphere) (hf : IsMobius f)
    {p : Fin 3 → Sphere} (hp : DistinctMarks p) :
    normalizingMap (fun i => f (p i)) = (normalizingMap p).trans f := by
  symm
  apply normalizingMap_unique (f.injective.comp hp) _
    (isMobius_trans f _ hf (normalizingMap_mobius p))
  intro i
  change f (normalizingMap p (standardMarks i)) = _
  rw [(normalizingMap_spec hp).2 i]
  rfl

theorem measurable_state_pair {X : Type} [MeasurableSpace X]
    {H : X → HMinusOne} {μ : X → Measure Sphere}
    (hH : Measurable H) (hμ : Measurable μ) :
    Measurable (fun x => (H x, probabilityVersion (μ x)) : X → State) := by
  letI := TopologicalSpace.metrizableSpaceMetric Sphere
  letI := TopologicalSpace.metrizableSpaceMetric SphereProbability
  change @Measurable X (HMinusOne × SphereProbability) _ (borel _) _
  rw [← @BorelSpace.measurable_eq _ _ _
    (Prod.borelSpace (α := HMinusOne) (β := SphereProbability))]
  exact hH.prodMk (P11.measurable_probabilityVersion.comp hμ)

theorem measurable_resampledState :
    Measurable (fun x : State × (Fin 3 → Sphere) => resampledState x.1 x.2) := by
  have hH : Measurable (fun x : State × (Fin 3 → Sphere) => x.1.1) :=
    continuous_fst.measurable.comp measurable_fst
  have hμ : Measurable (fun x : State × (Fin 3 → Sphere) =>
      (x.1.2 : Measure Sphere)) :=
    P49.state_area_measurable.comp measurable_fst
  have hp : Measurable (fun x : State × (Fin 3 → Sphere) =>
      (x.1.2 : Measure Sphere).map (normalizingMap x.2).symm) :=
    P49.measurable_varying_reembeddedArea _ _ hμ measurable_snd (fun x => x.1.2.prop)
  convert measurable_state_pair
    (measurable_normalizing_recoordinate.comp (hH.prodMk measurable_snd)) hp using 1
  funext x
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (reembeddedArea (normalizingMap x.2) x.1.2 : Measure Sphere) =
      (probabilityVersion ((x.1.2 : Measure Sphere).map (normalizingMap x.2).symm) : Measure Sphere)
    haveI : IsProbabilityMeasure ((x.1.2 : Measure Sphere).map (normalizingMap x.2).symm) :=
      (Measure.isProbabilityMeasure_map_iff
        (normalizingMap x.2).symm.continuous.measurable.aemeasurable).2 x.1.2.prop
    rw [P11.probabilityVersion_eq]
    exact P49.reembeddedArea_exact _ _

end CriticalFK.P46
