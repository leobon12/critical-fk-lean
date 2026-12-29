import CriticalFK.P495FiniteMatching
import CriticalFK.P495LoopSides
import CriticalFK.P495RoundCharts

/-! P495: measurable finite loop tests for the chart readouts of a round placement. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open ST3 S08 S09 S48

def RoundPlacement.readTour {x : FiniteMarked} {side : Bool}
    (p : RoundPlacement x side) (e : SphereClosureMap) (i : SourceLoop x.1) : ParametrizedLoop :=
  if hi : P191.sourceTrace x.1 i ⊆ sourceClosedSide x side then p.chartTour i hi e else p.tour i

theorem RoundPlacement.readTour_continuous {x : FiniteMarked} {side : Bool}
    (p : RoundPlacement x side) (i : SourceLoop x.1) : Continuous (fun e => p.readTour e i) := by
  unfold RoundPlacement.readTour
  split_ifs with hi
  · exact ContinuousMap.continuous_precomp (p.tourDisk i hi)
  · exact continuous_const

def roundLoopsTest {x : FiniteMarked} {side : Bool} (p : RoundPlacement x side)
    (L : ST2.State × Loop → ℝ) (ε : ℝ) (r : CutRecord) : Prop :=
  FiniteLoopMatching r.1.2.1
    (fun i => i ≠ x.2.1 ∧ P191.sourceTrace x.1 i ⊆ sourceClosedSide x side)
    (fun l => l ≠ r.1.2.2.1 ∧ loopOnSide r.1.2.2.1 (recordSide r side) l)
    (fun i l => dLoop (loopOf (p.readTour (r.2.2.1 side) i)) l < ε ∧
      |(S03.bluePerimeter (ST1.representative x.1.2.1) i : ℝ) / S03.B x.1.1 - L (r.1.1, l)| < ε ∧
      |(S03.redPerimeter (ST1.representative x.1.2.1) i : ℝ) / S03.B x.1.1 - L (r.1.1, l)| < ε)
    (fun i => (loopOf (p.readTour (r.2.2.1 side) i)).diameter ≤ ε)
    (fun l => l.diameter ≤ ε)

theorem measurable_recordSide (side : Bool) : Measurable (fun r : CutRecord => recordSide r side) := by
  cases side
  · exact measurable_fst.snd.snd.snd
  · exact (measurable_of_finite Bool.not).comp measurable_fst.snd.snd.snd

theorem roundLoopsTest_measurable {x : FiniteMarked} {side : Bool}
    (p : RoundPlacement x side) {L : ST2.State × Loop → ℝ} (hL : Measurable L) (ε : ℝ) :
    MeasurableSet {r | roundLoopsTest p L ε r} := by
  haveI : PolishSpace Loop := loop_polish
  have hη (i : SourceLoop x.1) : Measurable (fun r : CutRecord =>
      loopOf (p.readTour (r.2.2.1 side) i)) :=
    loopOf_continuous.measurable.comp ((p.readTour_continuous i).measurable.comp
      ((measurable_pi_apply side).comp measurable_snd.snd.fst))
  apply measurableSet_finiteLoopMatching measurable_fst.snd.fst
  · intro i
    exact MeasurableSet.const _
  · intro i
    exact measurableSet_le (P13.diameter_continuous.measurable.comp (hη i)) measurable_const
  · exact (measurableSet_eq_fun measurable_snd measurable_fst.fst.snd.snd.fst).compl.inter
      (measurableSet_loopOnSide.preimage
        ((measurable_fst.fst.snd.snd.fst.prodMk ((measurable_recordSide side).comp measurable_fst)).prodMk
          measurable_snd))
  · exact measurableSet_le (P13.diameter_continuous.measurable.comp measurable_snd) measurable_const
  · intro i
    have hl : Measurable (fun q : CutRecord × Loop => L (q.1.1.1, q.2)) :=
      hL.comp (measurable_fst.fst.fst.prodMk measurable_snd)
    exact (measurableSet_lt (((hη i).comp measurable_fst).dist measurable_snd) measurable_const).inter
      ((measurableSet_lt ((measurable_const.sub hl).abs) measurable_const).inter
        (measurableSet_lt ((measurable_const.sub hl).abs) measurable_const))

#print axioms roundLoopsTest_measurable
end CriticalFK.P495
