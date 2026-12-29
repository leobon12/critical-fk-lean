import CriticalFK.P208CountSwap
import CriticalFK.P208GapShift

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter LQGMetric
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10 P202

/-- The two shapes and their real relative lift are retained together. -/
def markedLiftPair (x : (Wall × PlaneField) × Wall) :
    (Wall × Wall × ℝ) × PlaneField :=
  ((x.1.1, x.2, realWallGap x.1.2 x.2), x.1.2)

/-- Reversing the marked experiment changes the actual field by the
recorded real shift. It does not choose another representative modulo the period. -/
def reverseMarkedLift (x : (Wall × Wall × ℝ) × PlaneField) :
    (Wall × Wall × ℝ) × PlaneField :=
  ((x.1.2.1, x.1.1, -x.1.2.2), shift x.2 (-x.1.2.2))

theorem measurable_reverseMarkedLift : Measurable reverseMarkedLift := by
  exact (measurable_fst.snd.fst.prodMk
    (measurable_fst.fst.prodMk measurable_fst.snd.snd.neg)).prodMk
      (measurable_field_shift measurable_snd measurable_fst.snd.snd.neg)

theorem reverseMarkedLift_involutive : Function.Involutive reverseMarkedLift := by
  intro x
  simp only [reverseMarkedLift, neg_neg, Lib.N21_2.shift_shift,
    neg_add_cancel, Lib.N21_2.shift_zero]

theorem counted_markedLiftPair_aem (hb : S10.U6_1b) (p q : Bool)
    {E F : Set Wall} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hfin : cam p (Prod.snd ⁻¹' E) < ⊤)
    (hfin' : cam q (Prod.snd ⁻¹' F) < ⊤) :
    AEMeasurable markedLiftPair
      ((jl p E).compProd ((realLiftCount q hF).comap Prod.snd measurable_snd)) := by
  have hr := (counted_jl_reverse hb p q hE hF hfin hfin').1
  have hg : AEMeasurable (fun x : (Wall × PlaneField) × Wall =>
      realWallGap x.1.2 x.2)
        ((jl p E).compProd ((realLiftCount q hF).comap Prod.snd measurable_snd)) :=
    ((measurable_distOn_apply _).comp measurable_fst.snd).aemeasurable.sub
      ((measurable_distOn_apply _).comp_aemeasurable hr.fst.snd)
  exact (measurable_fst.fst.aemeasurable.prodMk
    (measurable_snd.aemeasurable.prodMk hg)).prodMk measurable_fst.snd.aemeasurable

/-- The retained relative lift changes sign when the two counts are
exchanged, and reconstructs the new full plane field. -/
theorem counted_reverse_marked_eq (hb : S10.U6_1b) (p q : Bool)
    {E F : Set Wall} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hfin : cam p (Prod.snd ⁻¹' E) < ⊤)
    (hfin' : cam q (Prod.snd ⁻¹' F) < ⊤) :
    ∀ᵐ x ∂(jl p E).compProd ((realLiftCount q hF).comap Prod.snd measurable_snd),
      markedLiftPair (reverseLift x) = reverseMarkedLift (markedLiftPair x) := by
  filter_upwards [counted_jl_good hb p q hE hF hfin hfin'] with x hx
  have hW : LiftAtWall (reduceField commonPeriod x.1.2) x.1.1
      (liftAtWall (reduceField commonPeriod x.1.2) x.1.1) := hx.2.2.1 ▸ hx.2.2.2.1
  have hg := realWallGap_reverse hW hx.2.2.2.2
  rw [← hx.2.2.1] at hg
  have ht := realWallGap_reconstruct hx.2.2.2.2
  have ht' : liftAtWall (reduceField commonPeriod x.1.2) x.2 =
      shift x.1.2 (-realWallGap x.1.2 x.2) := by
    conv_rhs => lhs; rw [ht]
    rw [Lib.N21_2.shift_shift, add_neg_cancel, Lib.N21_2.shift_zero]
  exact Prod.ext (Prod.ext rfl (Prod.ext rfl hg)) ht'

/-- Exact reversal of the counted law with both physical walls, the real
gap, and the entire real field retained. -/
theorem counted_marked_reverse (hb : S10.U6_1b) (p q : Bool)
    {E F : Set Wall} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hfin : cam p (Prod.snd ⁻¹' E) < ⊤)
    (hfin' : cam q (Prod.snd ⁻¹' F) < ⊤) :
    (((jl p E).compProd ((realLiftCount q hF).comap Prod.snd measurable_snd)).map
      markedLiftPair).map reverseMarkedLift =
        ((jl q F).compProd ((realLiftCount p hE).comap Prod.snd measurable_snd)).map
          markedLiftPair := by
  have hm := counted_markedLiftPair_aem hb p q hE hF hfin hfin'
  obtain ⟨hr, he⟩ := counted_jl_reverse hb p q hE hF hfin hfin'
  have hn := counted_markedLiftPair_aem hb q p hF hE hfin' hfin
  rw [← he] at hn
  rw [AEMeasurable.map_map_of_aemeasurable measurable_reverseMarkedLift.aemeasurable hm,
    ← he, AEMeasurable.map_map_of_aemeasurable hn hr]
  exact Measure.map_congr
    ((counted_reverse_marked_eq hb p q hE hF hfin hfin').mono fun _ h => h.symm)

end CriticalFK.P208
