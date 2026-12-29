import CriticalFK.P32Points
import CriticalFK.P32CauchyRegular

/-! The two coordinate processes, in either orientation. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.CauchyCoordinates
open MoT.Lev
variable {P : Measure PairPath}

lemma measurable_coordinate (side : Bool) (t : ℝ≥0) :
    Measurable (fun w : PairPath => coordinate side w t) := by
  have h : Measurable (fun w : PairPath => w.val t) :=
    F04.measurable_cadlag_evaluation.comp (measurable_id.prodMk measurable_const)
  cases side
  · exact h.fst
  · exact h.snd

lemma levy_coordinate (hP : IsCauchyPairLaw P) (side : Bool) : IsLevy (fun t w => coordinate side w t) P := by
  cases side
  · exact hP.2.1
  · exact hP.2.2.1

lemma law_coordinate (hP : IsCauchyPairLaw P) (side : Bool) (t : ℝ≥0) :
    HasLaw (fun w => coordinate side w t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P := by
  cases side
  · exact hP.2.2.2.2.1 t
  · exact hP.2.2.2.2.2 t

lemma cadlag_coordinate (side : Bool) (w : PairPath) : IsCadlag (coordinate side w) := by
  cases side
  · exact w.2.continuous_comp continuous_fst
  · exact w.2.continuous_comp continuous_snd

lemma measurable_oriented (side up : Bool) (t : ℝ≥0) :
    Measurable (fun w : PairPath => oriented up (coordinate side w) t) := by
  cases up
  · exact measurable_coordinate side t
  · exact (measurable_coordinate side t).neg

lemma levy_oriented (hP : IsCauchyPairLaw P) (side up : Bool) :
    IsLevy (fun t w => oriented up (coordinate side w) t) P := by
  cases up
  · exact levy_coordinate hP side
  · simpa only [oriented, Bool.true_eq, if_true, neg_one_mul] using
      F04.Transfer.levy_scale (levy_coordinate hP side) (-1)

lemma law_oriented (hP : IsCauchyPairLaw P) (side up : Bool) (t : ℝ≥0) :
    HasLaw (fun w => oriented up (coordinate side w) t)
      (cauchyMeasure 0 (F04.cauchyTimeScale t)) P := by
  letI := hP.1
  cases up
  · exact law_coordinate hP side t
  · exact CauchyRegularity.neg_law (law_coordinate hP side t)

lemma oriented_avoids (hP : IsCauchyPairLaw P) (side up : Bool) {a : ℝ} (ha : a ≠ 0) :
    ∀ᵐ w ∂P, ∀ t, oriented up (coordinate side w) t ≠ a := by
  cases up
  · exact (cauchy_points hP side ha).mono fun w hw t => (hw.1 t).1
  · filter_upwards [cauchy_points hP side (neg_ne_zero.2 ha)] with w hw t he
    exact (hw.1 t).1 (by change -coordinate side w t = a at he; linarith)

#print axioms oriented_avoids
end CriticalFK.P32.CauchyCoordinates
