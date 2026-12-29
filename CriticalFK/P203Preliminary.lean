import CriticalFK.P203Campbell
import CriticalFK.P203WallMeasurable

/-! The geometric construction need not establish the collection-selector
and sample sigma-finiteness clauses separately. The loop-marginal
sigma-finiteness clause remains an explicit obligation. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.P203
open CriticalFK.S10

theorem preliminaryCoupling_iff (p : Bool) (Q : Measure WallSample) :
    PreliminaryCoupling p Q ↔
      IsProbabilityMeasure Q ∧ Q.map Prod.fst = auxiliaryLaw ∧
      (∀ᵐ x ∂Q, ValidSystem p x.2) ∧
      (∃ ν : ProbabilityMeasure ST3.LoopCollection,
        ST3.IsWholePlaneNestedCLE4 ν ∧
          Q.map (fun x => unmarked x.2) = (ν : Measure _)) ∧
      (∀ᵐ x ∂wallCampbell Q, LiftAtWall x.1.1 x.2 (liftAtWall x.1.1 x.2)) ∧
      SideGaussian (wallCampbell Q) ∧
      (∀ᵐ x ∂wallCampbell Q, ∀ s,
        pt '' (sideLayer x s).trace = sideCarpet x.1.2 x.2 s \ {pole}) ∧
      SigmaFinite ((wallCampbell Q).map Prod.snd) := by
  constructor
  · rintro ⟨hQ, hfield, hvalid, _, hCLE, _, hLift, hGauss, hcarpet, hMarg⟩
    exact ⟨hQ, hfield, hvalid.mono (fun _ h => h.1), hCLE,
      hLift, hGauss, hcarpet, hMarg⟩
  · rintro ⟨hQ, hfield, hvalid, hCLE, hLift, hGauss, hcarpet, hMarg⟩
    let : IsProbabilityMeasure Q := hQ
    refine ⟨hQ, hfield, ?_, measurable_unmarked_sample, hCLE,
      wallCampbell_sigmaFinite hvalid, hLift, hGauss, hcarpet, hMarg⟩
    exact hvalid.mono (fun _ h => ⟨h, valid_enumerates_unmarked h⟩)

end CriticalFK.P203
