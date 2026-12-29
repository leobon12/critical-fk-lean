import CriticalFK.P495LoopsAlong
import CriticalFK.P495FlagsAlong
import CriticalFK.P495AreaAlong

/-! P495: all estimates on one closed side, before adding the area marks. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S48 S09 S08 ST3

structure BareSideNear (ε : ℝ) (x : FiniteMarked) (r : CutRecord)
    (S : Set Sphere) (H : Source x.1 ≃ₜ Sphere) (η : SourceLoop x.1 → ParametrizedLoop) : Prop where
  flags : ∀ v p q, H (ST1.flagInclusion _ v p) ∈ S → H (ST1.flagInclusion _ v q) ∈ S →
    dist (H (ST1.flagInclusion _ v p)) (H (ST1.flagInclusion _ v q)) < ε
  area : ∀ A : Set Sphere, IsClosed A → placedArea x.1 H (A ∩ S) ≤
    (r.1.1.2 : Measure Sphere) (Metric.thickening ε A ∩ S) + ENNReal.ofReal ε
  loops : SideLoopsNear ε x r.1.2.1 r.1.2.2.1 (intrinsicLength r.1.1) S H η

theorem collar_placed {x : FiniteMarked} {c : P191.CutCode} {e} {side : Bool}
    {F : Frame (codeDisk c side)} {G : Source x.1 ≃ₜ Sphere}
    {η : SourceLoop x.1 → ParametrizedLoop} (hc : Collar x c e side F G η)
    (hf : PositivePlacement (capSample F.cap) F.place) {H : Sphere ≃ₜ Sphere}
    (hH : PositiveSphere H) : P191.Placed x.1 (G.trans H) (postTour H η) := by
  refine ⟨PositivePlacement.post (hc.2.1 hf) hH, fun i => ⟨H.injective.comp (hc.1 i).1, ?_⟩⟩
  change range (H ∘ η i) = _
  rw [range_comp, (hc.1 i).2, image_image]
  rfl

theorem side_tolerance_along (hO : CriticalFK.S48.BoundaryOrientation)
    {r : CutRecord} (hr : RecordGood r) (side : Bool)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {x : ℕ → FiniteMarked}
    (hsize : ∀ j, (x j).1.1 = n j) {c : ℕ → P191.CutCode}
    (hnear : ∀ ε > 0, ∀ᶠ j in atTop, PairNear ε (n j) (c j) (recordPair r))
    (H : Sphere ≃ₜ Sphere) (hH : PositiveSphere H)
    (he : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, H (OnePoint.some z) = closureExtension (r.2.2.1 side) z)
    (hS : H '' closedDisc = closure (sideDomain r.1.2.2.1 (recordSide r side)))
    (b : Occurrence (r.2.2.2 side) ≃
      {i : Occurrence r.1.2.1 // occurrenceLoop i ≠ r.1.2.2.1 ∧
        (occurrenceLoop i).trace ⊆ closure (sideDomain r.1.2.2.1 (recordSide r side))})
    (hb : ∀ i, occurrenceLoop (b i).val = (occurrenceLoop i).map H ∧
      intrinsicLength r.1.1 (occurrenceLoop (b i).val) =
        r.2.1.1.1 * cutLength (sideDisk (recordPair r) side 0).1.1 (occurrenceLoop i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ j in atTop, ∀ (u : ℝ) (t : ST1.Flag (x j).1.1) (e), CutDarts (x j) t (c j) e →
      ∀ (F : Frame (codeDisk (c j) side)) (G : Source (x j).1 ≃ₜ Sphere)
        (η : SourceLoop (x j).1 → ParametrizedLoop), Collar (x j) (c j) e side F G η →
        SpatialNear δ ∅ F (sideDisk (recordPair r) side u) →
        AreaNear δ ∅ F (sideDisk (recordPair r) side u) →
        P191.Placed (x j).1 (G.trans H) (postTour H η) ∧
          BareSideNear ε (x j) r (closure (sideDomain r.1.2.2.1 (recordSide r side)))
            (G.trans H) (postTour H η) := by
  have hs : 0 < r.2.1.1.1 := hr.valid.1.1
  obtain ⟨δf, hδf, hf⟩ := flags_tolerance_along hr side hn hnear H hS hε
  obtain ⟨δa, hδa, ha⟩ := area_tolerance_along hr side hn hsize hnear H he hS subset_closure hε
  obtain ⟨δl, hδl, hl⟩ := loops_tolerance_along hr side hn hsize hnear H hS b hb hε
  obtain ⟨δo, hδo, K, ho⟩ := boundaryOrientation_sideDisk hO hs side (hr.regular side)
  let δ := min δf (min δa (min δl δo))
  have hdF : δ ≤ δf := min_le_left _ _
  have hdA : δ ≤ δa := (min_le_right _ _).trans (min_le_left _ _)
  have hdL : δ ≤ δl := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdO : δ ≤ δo := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ, lt_min hδf (lt_min hδa (lt_min hδl hδo)), ?_⟩
  filter_upwards [hf, ha, hl,
    (pair_perimeter_top hn hs hnear side).eventually (eventually_ge_atTop K)]
    with j hjf hja hjl hjk u t e hcut F G η hc hsp har
  refine ⟨collar_placed hc (ho u _ F hjk (spatialNear_mono hdO hsp).1) hH, ?_, ?_, ?_⟩
  · exact hjf u t e hcut F G η hc (spatialNear_mono hdF hsp).1 (spatialNear_mono hdF hsp).2.1
  · exact hja u e F G η hc (spatialNear_mono hdA hsp).2.1 (areaNear_mono hdA har)
  · exact hjl u t e hcut F G η hc (spatialNear_mono hdL hsp).2.2

#print axioms side_tolerance_along
end CriticalFK.P495
