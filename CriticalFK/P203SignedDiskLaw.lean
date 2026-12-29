import CriticalFK.P203SignedCollection
import CriticalFK.P203SignedAgreement
import CriticalFK.P203FieldCoupling

/-! The disk law is the graph of the signed reader of its original field.
Its unsigned marginal is the S43 disk law for every constant boundary value.
This is the joint law to which the local coupling must be applied. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P203
open S10 P38

def signedDiskSample (U : Window) (c : ℝ) (k : Fld U) : Fld U × WallSystem :=
  (k, signedDiskSystem U c k)

theorem measurable_signedDiskSample (hF : S43.U6_1a)
    {U : Window} (hU : Bornology.IsBounded (points U)) (c : ℝ) :
    Measurable (signedDiskSample U c) :=
  measurable_id.prodMk ((measurable_signedDiskSystem hF.1 hU).comp
    (measurable_const.prodMk measurable_id))

def signedDiskLaw (hF : S43.U6_1a) (U : Window) (hU : S43.BoundedDisk U) (c : ℝ) :
    ProbabilityMeasure (Fld U × WallSystem) := by
  let : IsProbabilityMeasure (gffLaw U (fun _ => c)) :=
    P202.isProbability_gff (LQGMetric.zbAdmissible_of_isBounded hU.2) c
  exact ⟨(gffLaw U (fun _ => c)).map (signedDiskSample U c),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_signedDiskSample hF hU.2 c).aemeasurable).2 inferInstance⟩

theorem signedDiskLaw_field (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    (signedDiskLaw hF U hU c : Measure (Fld U × WallSystem)).map Prod.fst =
      gffLaw U (fun _ => c) := by
  change ((gffLaw U (fun _ => c)).map (signedDiskSample U c)).map Prod.fst = _
  rw [Measure.map_map measurable_fst (measurable_signedDiskSample hF hU.2 c)]
  exact Measure.map_id

theorem signedDiskLaw_unmarked (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    (signedDiskLaw hF U hU c : Measure (Fld U × WallSystem)).map
      (fun x => unmarked x.2) = (s43DiskLaw hF U hU : Measure ST3.LoopCollection) := by
  change ((gffLaw U (fun _ => c)).map (signedDiskSample U c)).map _ = _
  rw [Measure.map_map
    (show Measurable (fun x : Fld U × WallSystem => unmarked x.2) from
      measurable_unmarked.comp measurable_snd)
    (measurable_signedDiskSample hF hU.2 c)]
  calc
    _ = (gffLaw U (fun _ => c)).map (nestingCollectionReader U c) :=
      Measure.map_congr (ae_unmarked_signedDiskSystem hF hU c)
    _ = _ := s43_nestingReader_law_independent_height hF hU c

/-- Retain the local quotient field in the same measurable observation. -/
def signedDiskObservation (U N : Window) (c : ℝ) (k : Fld U) :
    LocalAuxiliaryField N × WallSystem :=
  (reduceField commonPeriod (restrictField N k), signedDiskSystem U c k)

theorem measurable_signedDiskObservation (hF : S43.U6_1a)
    {U N : Window} (hU : Bornology.IsBounded (points U)) (hNU : N ≤ U) (c : ℝ) :
    Measurable (signedDiskObservation U N c) :=
  ((Lib.N21_2Fin.measurable_reduce _).comp (Lib.N25_2.measurable_restrictField hNU)).prodMk
    ((measurable_signedDiskSystem hF.1 hU).comp (measurable_const.prodMk measurable_id))

/-- Correctness is stated on the field sample space. No measurability of
uncountable geometric tests is silently needed to push an a.e. event. -/
theorem signedDiskSample_spec (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (p : Bool) :
    ∀ᵐ k ∂gffLaw U (fun _ => integerHeight (if p then 1 else 0)),
      let c := integerHeight (if p then 1 else 0)
      ValidSystem p (signedDiskSample U c k).2 ∧
      Enumerates (signedDiskSample U c k).2 (nestingCollectionReader U c k) ∧
      S43.IsNestedReadout U c k (unmarked (signedDiskSample U c k).2) ∧
      SignedCellReading U c k := by
  let c := integerHeight (if p then 1 else 0)
  filter_upwards [ae_signedDiskSystem_valid hF hU p,
    ae_signedDiskSystem_enumerates hF hU c,
    s43_ae_nestingCollectionReader hF hU c,
    ae_signedCellReading hF hU c] with k hv he hr hh
  refine ⟨hv, he, ?_, hh⟩
  change S43.IsNestedReadout U c k (unmarked (signedDiskSystem U c k))
  rw [unmarked_eq_of_enumerates he]
  exact hr.1

end CriticalFK.P203
