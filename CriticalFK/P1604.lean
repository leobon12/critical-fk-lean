import CriticalFK.P1604Window
import CriticalFK.P1604Ring
import CriticalFK.P557Plan

/-! P1604: `P557.Gap6`, U8.2-localclass for the fields of the actual maps (pp. 138--139). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1604
open S01 S15 I01 P557 MoT.S03S2

/-- In the chart `marks`. -/
theorem surfaceLocalClass (h : S02.CLE4SphereLaw) (hU : S10.U6_1b) (hB : P705.BothColours) : SurfaceLocalClass := by
  intro Ω _ x hx
  have hi := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of h hU)
  have hF : AEMeasurable (inputFields .marks) (fieldInputLaw .marks x) := (hi .free Ω x hx .marks (by decide)).2.2.2.1
  obtain ⟨c1, c2⟩ := P701.fieldsLaw_class h hU hi hB hx
  rw [P701.realLaw_free] at c1 c2
  rw [real_eq] at c1 c2
  have mP : Measurable protoPair := P519.zoomPair_measurable ringWindow 10 one_pos 0
  refine ⟨?_, fun W R hK hR => ?_⟩
  · have e : (P557.inputLaw x).map (fun v => protoPair (chartFields v)) = (P701.fieldsLaw x).map protoPair :=
      (AEMeasurable.map_map_of_aemeasurable mP.aemeasurable hF).symm
    rw [e]
    exact proto_ac.trans (c2.map mP)
  · have mW := P589.localFields_measurable W
    have e : (P557.inputLaw x).map (fun v => S16.localFields W (chartFields v)) = (P701.fieldsLaw x).map (S16.localFields W) :=
      (AEMeasurable.map_map_of_aemeasurable mW.aemeasurable hF).symm
    rw [e]
    exact (c1.map mW).trans (window_ac hK hR)

/-- **`P557.Gap6`.** -/
theorem Gap6_of (h : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1)
    (hX : CriticalFK.I01.WholeWallExhaustion) : CriticalFK.P557.Gap6 :=
  surfaceLocalClass h h6.1 (P705.BothColours_of h h9 h6 hX)

end CriticalFK.P1604
#print axioms CriticalFK.P557.Gap6
#print axioms CriticalFK.P1604.Gap6_of
