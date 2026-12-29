import CriticalFK.P589Charts
import CriticalFK.P589Colours
import CriticalFK.P589Passage
import CriticalFK.P589NullCopy

/-! Assembly of P589 for all three charts and for the field extension. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P589
open I01

def forwardStage (g : ReadChart) (s : S09.SphereSample)
    (f : ST1.Sphere ≃ₜ ST1.Sphere) : ST1.Sphere ≃ₜ ST1.Sphere :=
  if g = .finite then Homeomorph.refl _ else (gaugeMap g s).symm.trans f

theorem forwardStage_inverse (g : ReadChart) (s : S09.SphereSample)
    (f : ST1.Sphere ≃ₜ ST1.Sphere) :
    (⟨(forwardStage g s f).symm, (forwardStage g s f).symm.continuous⟩ : C(_, _)) =
      stageMap g s f := by
  cases g <;> ext z <;> simp [forwardStage, stageMap, gaugeMap]

theorem forwardStage_measurable {Ω : Type} [MeasurableSpace Ω]
    (x : SpatialData Ω) (T : ℕ → ℝ) (hx : IsEarlySpatialExtraction x T)
    (g : ReadChart) (j : ℕ) : Measurable (fun ω =>
      (⟨forwardStage g (x.limit ω) (x.coordinate ω j),
        (forwardStage g (x.limit ω) (x.coordinate ω j)).continuous⟩ : C(_, _))) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro z
  have hf := hx.2.2.2.2.2 j
  cases g with
  | finite => simpa [forwardStage] using (measurable_const : Measurable (fun _ : Ω => z))
  | sphere => simpa [forwardStage, gaugeMap] using
      (ContinuousMap.measurable_iff_eval.mp hf z)
  | marks =>
    have hn := P48.measurable_normalizingMap.comp
      (hx.1.2.2.2.1.snd.prodMk (measurable_const (a := z)))
    have he := continuous_eval.measurable.comp (hf.prodMk hn)
    simpa [forwardStage, gaugeMap, S16.prescribedNormalization, Function.comp_def] using he

theorem placedLength_measurable (hv : I01.VariationalMeasurability_repaired)
    {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω) (T : ℕ → ℝ)
    (hx : IsEarlySpatialExtraction x T) (g : ReadChart) (j q k : ℕ) :
    Measurable (fun ω => (placedLength (spatialMap g x ω) (fun _ => 1)).value j q k) := by
  have hm := variational_arbitrary_chart hv x hx.1 hx.2.2.2.2.2
    (fun ω i => forwardStage g (x.limit ω) (x.coordinate ω i))
    (forwardStage_measurable x T hx g) j q k
  unfold spatialMap
  simpa only [forwardStage_inverse] using hm

theorem SpatialProfilesMeasurable_of (hv : I01.VariationalMeasurability_repaired) :
    I01.SpatialProfilesMeasurable := by
  intro Ω _ x T hx
  refine ⟨hx.1.2.1, hx.1.2.2.2.1, Measurable.of_eval fun g => ?_⟩
  have hp := placedPassage_measurable x T (fun j => (hx.1.2.2.1 j).1) g
    (spatialMap_measurable x T hx g)
  have hl := placedLength_measurable hv x T hx g
  refine Measurable.of_eval fun a => Measurable.of_eval fun q => ?_
  exact ((Measurable.iSup fun k => Measurable.liminf fun j => hp j q k).prodMk
    (Measurable.iSup fun k => Measurable.limsup fun j => hp j q k)).prodMk
    ((Measurable.iSup fun k => Measurable.liminf fun j => hl j q k).prodMk
    (Measurable.iSup fun k => Measurable.limsup fun j => hl j q k))

theorem FieldInputMeasurable_of (hf : I01.FieldCompanionExtension) :
    I01.FieldInputMeasurable := by
  intro κ Ω _ x hx g hg
  obtain ⟨hp, hm⟩ := surfaceLaw_properties hf gaugeTarget_measurable κ x hx g
  have hpres : MeasurePreserving Prod.fst (surfaceLaw g x) x.primary.law :=
    ⟨measurable_fst, hm⟩
  refine ⟨hp, hm, ?_, (inputFields_measurable gaugeTarget_measurable g).aemeasurable,
    fun U => ⟨localPair_standardBorel U,
      ((localFields_measurable U).comp
        (inputFields_measurable gaugeTarget_measurable g)).aemeasurable⟩⟩
  exact ((SurfaceInputMeasurable_of κ Ω x hx).2.comp_quasiMeasurePreserving
    hpres.quasiMeasurePreserving).prodMk measurable_snd.aemeasurable

#print axioms SpatialProfilesMeasurable_of
#print axioms FieldInputMeasurable_of

end CriticalFK.P589
