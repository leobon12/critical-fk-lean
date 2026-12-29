import CriticalFK.P1604Core
import CriticalFK.P701FieldsLaw
import CriticalFK.P342Handin
import CriticalFK.P519Fields
import CriticalFK.P557Kernels

/-! P1604: on a window without marks the two fields of the sphere are absolutely continuous to the prototype pair. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1604
open S01 S15 I01 P557 MoT.S03S2

theorem real_eq : P701.freeRealLaw = real := by
  have hS : Measurable fun p : PlaneField × ℝ => shift p.1 p.2 := Lib.N25_2.measurable_shiftMap
  have hq : Measurable fun s : ST2.State => ST2.localField 2 s.1 :=
    (P11.measurable_localField 2).comp continuous_fst.measurable
  have a1 : P701.unitRealLaw.prod (gaussianReal 0 1) = ((ST2.Pcrit : Measure ST2.State).prod (gaussianReal 0 1)).map
      (Prod.map (fun s => ST2.localField 2 s.1) id) := by
    rw [← Measure.map_prod_map _ _ hq measurable_id, Measure.map_id]; rfl
  rw [P701.freeRealLaw, a1, Measure.map_map hS (hq.prodMap measurable_id)]; rfl

theorem markfree_sampled {K : Set ℂ} (hK : MarkFree K) : K ⊆ points sampledPlaneWindow := by
  have h1 : IsOpen ({0, 1} : Set ℂ)ᶜ := (Set.toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl
  change K ⊆ interior ({0, 1} : Set ℂ)ᶜ
  rw [h1.interior_eq]
  rintro z hz (rfl | rfl)
  · exact hK.2.1 hz
  · exact hK.2.2 hz

/-- A window without marks: the local fields of the sphere have the null sets of the prototype. -/
theorem window_ac {W : Window} {R : ℝ} (hK : MarkFree (closure (points W))) (hR : closure (points W) ⊆ Metric.ball 0 R) :
    (real.prod S10.auxiliaryLaw).map (S16.localFields W) ≪ prototypePairLaw W R := by
  by_cases hne : (points W).Nonempty
  · have hρ : (∫ z, unitTest W z) = 1 := Lib.N25_2Pin.mass_unitTest hne
    have h1 := (P342.U8_2_localclass_of W R (unitTest W) hK.1 hR hρ).2.2.2
    have h2 := real_ac (unitTest W) hK.1 (markfree_sampled hK) hne hρ
    have mR : Measurable (restrictField (U := ⊤) W) := Lib.N2_3R.measurable_restrictField le_top
    have e : (real.prod S10.auxiliaryLaw).map (S16.localFields W) =
        (real.map (restrictField W)).prod (S10.auxiliaryLaw.map (S10.localField W)) :=
      (Measure.map_prod_map _ _ mR (P203.measurable_localField W)).symm
    rw [e]
    exact (h2.prod Measure.AbsolutelyContinuous.rfl).trans h1
  · -- the empty window: only one pair of fields
    have h1 := P519.fld_subsingleton hne
    have h2 : Subsingleton (S10.LocalAuxiliaryField W) :=
      ⟨fun a b => Quot.induction_on₂ a b fun h k => congrArg _ (Subsingleton.elim h k)⟩
    have h3 : IsProbabilityMeasure (exteriorGauge R) := P342.exterior_prob R
    have mG : Measurable (gaugePair W) := P342.measurable_gaugePair W
    have h4 : IsProbabilityMeasure (prototypePairLaw W R) := (Measure.isProbabilityMeasure_map_iff mG.aemeasurable).2 h3
    refine Measure.AbsolutelyContinuous.mk fun F _ h0 => ?_
    rcases F.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact measure_empty
    · have : F = univ := eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
      rw [this, measure_univ] at h0
      exact absurd h0 one_ne_zero

end CriticalFK.P1604
#print axioms CriticalFK.P1604.window_ac
