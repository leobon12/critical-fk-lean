import CriticalFK.P50Transfer
import CriticalFK.P50Pins

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open MoT.S03S2
open scoped ENNReal NNReal Classical

namespace CriticalFK.P50
open S01

/-- A finite-window reader may discard any sample-dependent additive constant. -/
theorem reader_ac {A : Type} [MeasurableSpace A] (R : CylinderField → A)
    (hR : Measurable R) (hRc : ∀ h c, R (shift h c) = R h)
    {T : ℝ} (hT : 0 ≤ T)
    (hRl : ∀ (X X' : C(ℝ, ℝ)) (Y : PlaneField),
      (∀ t ∈ Icc (-T) T, X t = X' t) → R (fieldOf X Y) = R (fieldOf X' Y))
    (a : ℝ) (hma : Measurable (cylinderShape a))
    (P : Measure ShapeSample) (hP : P ≪ shapeLaw)
    (h : ShapeSample → CylinderField) (c : ShapeSample → ℝ)
    (hc : ∀ ω, h ω = shift (cylinderShape a ω) (c ω)) (q : ℝ → ℝ)
    (hm : AEMeasurable (fun x : ShapeSample × ℝ => translateCylinder x.2 (h x.1))
      (translatedLaw P q)) :
    (translatedFieldLaw P h q).map R ≪
      wholePlaneLaw.map (fun h => R (restrictField deletedPlane h)) := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
  have href : Measurable (fun h : PlaneField => R (restrictField deletedPlane h)) :=
    hR.comp (Lib.N2_3R.measurable_restrictField le_top)
  have hnull : ∀ᵐ h ∂wholePlaneLaw, R (restrictField deletedPlane h) ∉ s :=
    (ae_map_iff href.aemeasurable hs.compl).1
      (measure_eq_zero_iff_ae_notMem.1 hs0)
  have hbase := translated_shape_ae a hma hT (hs.compl.preimage hR)
    (fun X X' Y he => by change R _ ∉ s ↔ R _ ∉ s; rw [hRl X X' Y he])
    (fun h c => by change R _ ∉ s ↔ R _ ∉ s; rw [hRc]) hnull
  have hp : translatedLaw P q ≪ shapeLaw.prod (volume : Measure ℝ) :=
    hP.prod (withDensity_absolutelyContinuous _ _)
  have ht : ∀ᵐ x ∂translatedLaw P q, R (translateCylinder x.2 (h x.1)) ∉ s := by
    filter_upwards [hp.ae_le hbase] with x hx
    rwa [hc, translate_shift, hRc]
  unfold translatedFieldLaw
  rw [AEMeasurable.map_map_of_aemeasurable hR.aemeasurable hm]
  apply measure_eq_zero_iff_ae_notMem.2
  exact (ae_map_iff (hR.comp_aemeasurable hm) hs.compl).2 ht

theorem finiteSlab_ac (a : ℝ) (hma : Measurable (cylinderShape a))
    (P : Measure ShapeSample) (hP : P ≪ shapeLaw)
    (h : ShapeSample → CylinderField) (c : ShapeSample → ℝ)
    (hc : ∀ ω, h ω = shift (cylinderShape a ω) (c ω)) (q : ℝ → ℝ)
    (hm : AEMeasurable (fun x : ShapeSample × ℝ => translateCylinder x.2 (h x.1))
      (translatedLaw P q)) : FiniteSlabAC (translatedFieldLaw P h q) := by
  constructor
  · intro u v huv ρ hρ
    have hV := slab_le_deleted u v
    refine ⟨hV, hρ, ?_⟩
    have hr := reader_ac (fun h : CylinderField => pin ρ (restrictField (slabWindow u v) h))
      (measurable_pin_restrict hV ρ)
      (fun h c => by rw [restrict_shift hV, pin_shift ρ hρ])
      (show 0 ≤ |u| + |v| by positivity)
      (fun X X' Y hX => congrArg (pin ρ) (fieldOf_local hV (slab_log_bound u v) hX Y))
      a hma P hP h c hc q hm
    simpa only [pinnedReference, rest_rest hV le_top] using hr
  · intro m V ρ hV
    have hle (j : Fin m) : V j ≤ deletedPlane :=
      subset_closure.trans (hV j).2.1
    obtain ⟨T, hT, hbound⟩ := compact_log_bound V (fun j => (hV j).1)
      (fun j => (hV j).2.1)
    refine ⟨fun j => ⟨hle j, (hV j).2.2⟩, ?_⟩
    have hr := reader_ac (jointPin V ρ) (measurable_jointPin V ρ hle)
      (jointPin_shift V ρ hle (fun j => (hV j).2.2)) hT
      (fun X X' Y hX => jointPin_fieldOf_local V ρ hle hbound hX Y)
      a hma P hP h c hc q hm
    simpa only [jointPin_rest V ρ hle] using hr

end CriticalFK.P50
