import CriticalFK.P705Joint
import CriticalFK.P701FieldsLaw
import CriticalFK.P705Defs
import CriticalFK.P192Limit
import CriticalFK.P208Contact
import CriticalFK.S10StatementsWalls

/-! P705: the field laws of an ordinary extraction and of a free surface have the same null sets (with the colours), their auxiliary
field is absolutely continuous, and whole walls pass to a second field with the same restriction. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P705
open I01

local instance : PolishSpace ST3.Loop := ST3.loop_polish
local instance : PolishSpace ST3.LoopCollection := ST3.collection_polish

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The fields of a free surface are typical fields of an ordinary extraction: both classes are those of an independent
pair, and both colourings occur in the extraction (`plain_ac_painted`). -/
theorem fields_ac (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) (hB : BothColours) {x : OrdinaryData Ω}
    (hx : IsOrdinaryExtraction x) {y : RawSurfaceData Ω'} (hy : IsSurface .free y) :
    (surfaceLaw .marks y).map (inputFields .marks ∘ fieldInput y) ≪ (ordinaryFieldLaw x).map (ordinaryFields x) := by
  have hK := P513.FieldCompanionExtension_of hC h6
  have hi := P589.FieldInputMeasurable_of hK
  have : IsMarkovKernel fieldCompanionKernel := hK.1
  have : IsProbabilityMeasure x.law := hx.2.1
  have e : P701.fieldsLaw y = (surfaceLaw .marks y).map (inputFields .marks ∘ fieldInput y) :=
    AEMeasurable.map_map_of_aemeasurable (P589.inputFields_measurable P589.gaugeTarget_measurable _).aemeasurable
      (hi .free Ω' y hy .marks (by decide)).2.2.1
  have hj : Measurable fun ω => (x.limit ω,x.height ω) := hx.2.2.2.1.prodMk hx.2.2.2.2.1
  have h1 := plain_ac_painted hB (ρ := P701.heightLaw .free) hx.2.2.2.2.2.2.1
  rw [P701.reference_sample hC h6] at h1
  rw [← e]
  refine (P701.fieldsLaw_ac hC h6 hi hy).trans (h1.trans (Eq.absolutelyContinuous ?_))
  rw [ordinaryFieldLaw_painted x hx.2.2.2.1, paintedFields,
    ← push_compProd (κ := (paintedKernel .marks).comap Prod.fst measurable_fst) hj,
    Measure.map_map paintedRead_measurable (hj.prodMap measurable_id)]
  congr 1

/-- The auxiliary field of a surface has no other null sets than those of its own law. -/
theorem auxiliary_ac (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) {y : RawSurfaceData Ω'} (hy : IsSurface .free y) :
    (surfaceLaw .marks y).map (fun s => s.2.1) ≪ S10.auxiliaryLaw := by
  have hi := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6)
  have hF := P589.inputFields_measurable P589.gaugeTarget_measurable .marks
  have hX := (hi .free Ω' y hy .marks (by decide)).2.2.1
  have : IsProbabilityMeasure S10.auxiliaryLaw := S10.auxiliaryLaw_spec.1
  have e : (P701.fieldsLaw y).map Prod.snd = (surfaceLaw .marks y).map (fun s => s.2.1) := by
    rw [P701.fieldsLaw, fieldInputLaw, AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hX,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hF.comp_aemeasurable hX)]
    rfl
  rw [← e]
  exact ((P701.fieldsLaw_ac hC h6 hi hy).map measurable_snd).trans Measure.quasiMeasurePreserving_snd.absolutelyContinuous

/-- A whole wall for one auxiliary field is one for every other field with the same walls inside U. -/
theorem enclosed_of_walls {K : Set ℂ} {U : Window} {h h' : PlaneField} {J J' : S10.AuxiliaryField}
    (hw : ∀ W, S10.Occurs (S10.walls false J) W → W.loop.trace ⊆ onSphere U →
      ∃ V, S10.Occurs (S10.walls false J') V ∧ S10.SameWall W V) (hF : Enclosed K U (h,J)) : Enclosed K U (h',J') := by
  obtain ⟨W, side, h1, h2, h3, h4, δ, hδ, h5⟩ := hF
  obtain ⟨V, hV, hs⟩ := hw W h1 (subset_union_right.trans h4)
  have hside := P208.sameWall_side hs
  refine ⟨V, side, hV, (P208.sameWall_valid_iff hs).1 h2, ?_, ?_, δ, hδ, ?_⟩
  · rwa [← hside]
  · rwa [← hside, ← hs.1]
  · rwa [← hside]

theorem enclosed_subset {K : Set ℂ} {U : Window} {F : PlaneField × S10.AuxiliaryField} (hF : Enclosed K U F) :
    K ⊆ (U : Set ℂ) := by
  obtain ⟨W, side, -, -, -, h4, δ, hδ, h5⟩ := hF
  intro v hv
  obtain ⟨u, hu, he⟩ := h4 (Or.inl (subset_closure (h5 v hv ⟨v,Metric.mem_closedBall_self hδ.le,rfl⟩)))
  rwa [← OnePoint.coe_injective he]

end CriticalFK.P705
