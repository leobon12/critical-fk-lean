import CriticalFK.P495RoundTests
import CriticalFK.P495TransportBound
import CriticalFK.P84Area

/-! P495: recovering the geometric closed sides from a round candidate. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S48 S09 S08 ST3

theorem source_standard (x : FiniteSample) : StandardBorelSpace (Source x) := by
  have := P70.flagSphere_t2 (ST1.representative x.2.1).1.val
  let _ := TopologicalSpace.metrizableSpaceMetric (Source x)
  have : PolishSpace (Source x) := inferInstance
  infer_instance

theorem RoundPlacement.post_rim {x : FiniteMarked} {side : Bool}
    (p : RoundPlacement x side) {r : CutRecord} (H : Sphere ≃ₜ Sphere)
    (hR : H '' (OnePoint.some '' Metric.sphere (0 : ℂ) 1) = r.1.2.2.1.trace) :
    (p.place.trans H) '' P191.sourceTrace x.1 x.2.1 = r.1.2.2.1.trace := by
  calc
    _ = H '' (p.place '' P191.sourceTrace x.1 x.2.1) := (image_image H p.place _).symm
    _ = _ := by rw [p.rim, hR]

theorem RoundPlacement.post_blue {x : FiniteMarked} {side : Bool}
    (p : RoundPlacement x side) {r : CutRecord} (hr : RecordGood r) (H : Sphere ≃ₜ Sphere)
    (hO : H '' (OnePoint.some '' Metric.ball (0 : ℂ) 1) = sideDomain r.1.2.2.1 (recordSide r side))
    (hS : H '' closedDisc = recordClosedSide r side) :
    (p.place.trans H) '' S03.blueSide (ST1.representative x.1.2.1) x.2.1 =
      sideDomain r.1.2.2.1 r.1.2.2.2 := by
  calc
    _ = H '' (p.place '' S03.blueSide (ST1.representative x.1.2.1) x.2.1) :=
      (image_image H p.place _).symm
    _ = _ := by rw [p.blue]; exact chart_round_blue hr side H hO hS

theorem closed_same_of_blue {x : FiniteMarked} {r : CutRecord} (hr : RecordGood r)
    (G₀ G₁ : Source x.1 ≃ₜ Sphere)
    (h₀ : G₀ '' S03.blueSide (ST1.representative x.1.2.1) x.2.1 = sideDomain r.1.2.2.1 r.1.2.2.2)
    (h₁ : G₁ '' S03.blueSide (ST1.representative x.1.2.1) x.2.1 = sideDomain r.1.2.2.1 r.1.2.2.2)
    (side : Bool) (z : Source x.1) :
    G₀ z ∈ recordClosedSide r side ↔ G₁ z ∈ recordClosedSide r side := by
  cases side
  · apply same_preimages G₀ G₁ (A := closure (S03.blueSide (ST1.representative x.1.2.1) x.2.1))
    · rw [G₀.image_closure, h₀]; rfl
    · rw [G₁.image_closure, h₁]; rfl
  · have he : recordClosedSide r true = (sideDomain r.1.2.2.1 r.1.2.2.2)ᶜ := by
      have hh := congrArg compl (sideDomain_compl_closure hr.central_simple hr.central_planar (!r.1.2.2.2))
      simpa only [recordClosedSide, recordSide, ↓reduceIte, Bool.not_not, compl_compl] using hh
    apply same_preimages G₀ G₁ (A := (S03.blueSide (ST1.representative x.1.2.1) x.2.1)ᶜ)
    · rw [G₀.image_compl, h₀, he]
    · rw [G₁.image_compl, h₁, he]

theorem round_test_area {x : FiniteMarked} {r : CutRecord} (hr : RecordGood r)
    (p₀ : RoundPlacement x false) (p₁ : RoundPlacement x true)
    (H₀ H₁ : Sphere ≃ₜ Sphere)
    (he₀ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, H₀ (OnePoint.some z) = closureExtension (r.2.2.1 false) z)
    (he₁ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, H₁ (OnePoint.some z) = closureExtension (r.2.2.1 true) z)
    (hS₀ : H₀ '' closedDisc = recordClosedSide r false)
    (hR₀ : (p₀.place.trans H₀) '' P191.sourceTrace x.1 x.2.1 = r.1.2.2.1.trace)
    (hsame : ∀ z, (p₀.place.trans H₀) z ∈ recordClosedSide r true ↔
      (p₁.place.trans H₁) z ∈ recordClosedSide r true)
    {ε : ℝ} (hε : 0 < ε) (hsmall : 3 * ε ≤ 1)
    (ha : roundAreaDistance p₀ p₁ r < ENNReal.ofReal ε) :
    (∀ A, IsClosed A → placedArea x.1 (p₀.place.trans H₀) (A ∩ recordClosedSide r false) ≤
      (r.1.1.2 : Measure Sphere) (Metric.thickening (3 * ε) A ∩ recordClosedSide r false) + ENNReal.ofReal (4 * ε)) ∧
    (∀ A, IsClosed A → placedArea x.1 (p₁.place.trans H₁) (A ∩ recordClosedSide r true) ≤
      (r.1.1.2 : Measure Sphere) (Metric.thickening (3 * ε) A ∩ recordClosedSide r true) + ENNReal.ofReal (4 * ε)) := by
  haveI := source_standard x.1
  have hf := (p₀.place.trans H₀).continuous.measurable
  have hg := (p₁.place.trans H₁).continuous.measurable
  have hS : MeasurableSet (recordClosedSide r false) := isClosed_closure.measurableSet
  change levyProkhorovEDist _ _ < _ at ha
  rw [roundColored_eq p₀ p₁ H₀ H₁ he₀ he₁ hS₀, readableClosedSide_eq hr] at ha
  obtain ⟨Q, hQ, hq₀, hq₁, hb⟩ := couple_observations
    (ST1.area (ST1.representative x.1.2.1).1.val) (r.1.1.2 : Measure Sphere)
    (coloredSplit_measurable hS hf hg) (coloredTarget_measurable hS) hε ha
  have hbad : Q {p | ¬ colorNear (3 * ε) (recordClosedSide r false)
      (p₀.place.trans H₀) (p₁.place.trans H₁) p} ≤ ENNReal.ofReal (4 * ε) := by
    refine (measure_mono ?_).trans hb
    intro p hp
    exact le_of_not_gt fun hh => hp (colorNear_of_colored_dist hsmall hh)
  apply color_coupling_area_bounds hq₀ hq₁ hS isClosed_closure.measurableSet
    (recordClosedSide_cover hr) hf hg hsame ?_ hbad
  change (ST1.area (ST1.representative x.1.2.1).1.val)
    ((p₀.place.trans H₀) ⁻¹' (recordClosedSide r false ∩ recordClosedSide r true)) = 0
  rw [recordClosedSide_inter hr, ← hR₀]
  have he : (p₀.place.trans H₀) ⁻¹' ((p₀.place.trans H₀) '' P191.sourceTrace x.1 x.2.1) =
      P191.sourceTrace x.1 x.2.1 := (p₀.place.trans H₀).injective.preimage_image _
  rw [he]
  exact P84.trace_null (ST1.representative x.1.2.1) x.2.1

#print axioms source_standard
#print axioms round_test_area
end CriticalFK.P495
