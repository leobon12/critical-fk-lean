import CriticalFK.P495RoundApprox
import CriticalFK.P495RoundAreaApprox
import CriticalFK.P495Normalize

/-! P495: the combined Borel tests and their deterministic geometric witnesses. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S48 S09 S08 ST3

def roundFullTest {x : FiniteMarked}
    (p : RoundPlacement x false × RoundPlacement x true)
    (L : ST2.State × Loop → ℝ) (ε : ℝ) (r : CutRecord) : Prop :=
  roundTest p.1 p.2 ε r ∧ roundLoopsTest p.1 L ε r ∧ roundLoopsTest p.2 L ε r

theorem roundFullTest_measurable {x : FiniteMarked}
    (p : RoundPlacement x false × RoundPlacement x true)
    {L : ST2.State × Loop → ℝ} (hL : Measurable L) (ε : ℝ) :
    MeasurableSet {r | roundFullTest p L ε r} :=
  (roundTest_measurable p.1 p.2 ε).inter
    ((roundLoopsTest_measurable p.1 hL ε).inter (roundLoopsTest_measurable p.2 hL ε))

theorem roundFlagsBound_mono {x : FiniteMarked} {side : Bool}
    {p : RoundPlacement x side} {ε δ : ℝ} (h : ε ≤ δ) {e : SphereClosureMap}
    (hp : roundFlagsBound p ε e) : roundFlagsBound p δ e :=
  fun t u v => (hp t u v).trans h

theorem roundSeamBound_mono {x : FiniteMarked}
    {p₀ : RoundPlacement x false} {p₁ : RoundPlacement x true}
    {ε δ : ℝ} (h : ε ≤ δ) {e : Bool → SphereClosureMap}
    (hp : roundSeamBound p₀ p₁ ε e) : roundSeamBound p₀ p₁ δ e :=
  fun z => (hp z).trans h

theorem roundLoopsTest_mono {x : FiniteMarked} {side : Bool}
    {p : RoundPlacement x side} {ε δ : ℝ} (h : ε ≤ δ) {L : ST2.State × Loop → ℝ} {r : CutRecord}
    (hp : roundLoopsTest p L ε r) : roundLoopsTest p L δ r := by
  exact FiniteLoopMatching.imp (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (fun _ _ _ _ hi => ⟨hi.1.trans_le h, hi.2.1.trans_le h, hi.2.2.trans_le h⟩)
    (fun _ _ hi => hi.trans h) (fun _ _ hi => hi.trans h) hp

theorem roundFlagsBound_of_side {x : FiniteMarked} {side : Bool}
    (p : RoundPlacement x side) {r : CutRecord} (H : Sphere ≃ₜ Sphere)
    (he : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, H (OnePoint.some z) = closureExtension (r.2.2.1 side) z)
    (hS : H '' closedDisc = recordClosedSide r side) {ε : ℝ}
    (h : BareSideNear ε x r (recordClosedSide r side) (p.place.trans H) (postTour H p.tour)) :
    roundFlagsBound p ε (r.2.2.1 side) := by
  intro t u v
  rw [p.chart_eq he, p.chart_eq he]
  exact (h.flags t u.val v.val ((p.post_closed_iff H hS _).2 u.property)
    ((p.post_closed_iff H hS _).2 v.property)).le

theorem roundSeamBound_of_seamed {x : FiniteMarked}
    (p₀ : RoundPlacement x false) (p₁ : RoundPlacement x true)
    {r : CutRecord} (H₀ H₁ : Sphere ≃ₜ Sphere)
    (he₀ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, H₀ (OnePoint.some z) = closureExtension (r.2.2.1 false) z)
    (he₁ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, H₁ (OnePoint.some z) = closureExtension (r.2.2.1 true) z)
    {ε : ℝ}
    (h : Seamed ε x r (p₀.place.trans H₀) (p₁.place.trans H₁) (postTour H₀ p₀.tour) (postTour H₁ p₁.tour)) :
    roundSeamBound p₀ p₁ ε r.2.2.1 := by
  intro z
  rw [p₀.chart_eq he₀, p₁.chart_eq he₁]
  exact (h.seam z.val z.property).le

theorem roundFullTest_of_approx {x : FiniteMarked} {r : CutRecord}
    (hr : RecordGood r) {L : ST2.State × Loop → ℝ}
    (hL : ∀ j : Occurrence r.1.2.1, L (r.1.1, occurrenceLoop j) = intrinsicLength r.1.1 (occurrenceLoop j))
    (p₀ q₀ : RoundPlacement x false) (p₁ q₁ : RoundPlacement x true)
    (H₀ H₁ : Sphere ≃ₜ Sphere)
    (he₀ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, H₀ (OnePoint.some z) = closureExtension (r.2.2.1 false) z)
    (he₁ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, H₁ (OnePoint.some z) = closureExtension (r.2.2.1 true) z)
    (hS₀ : H₀ '' closedDisc = recordClosedSide r false)
    (hS₁ : H₁ '' closedDisc = recordClosedSide r true)
    {ε : ℝ} (hε : 0 < ε)
    (h : Seamed (ε / 8) x r (p₀.place.trans H₀) (p₁.place.trans H₁) (postTour H₀ p₀.tour) (postTour H₁ p₁.tour))
    (hg₀ : ∀ z, dist (H₀ (q₀.place z)) (H₀ (p₀.place z)) < ε / 8)
    (hg₁ : ∀ z, dist (H₁ (q₁.place z)) (H₁ (p₁.place z)) < ε / 8)
    (ht₀ : ∀ i, dLoop (loopOf (postTour H₀ q₀.tour i)) (loopOf (postTour H₀ p₀.tour i)) ≤ ε / 8)
    (ht₁ : ∀ i, dLoop (loopOf (postTour H₁ q₁.tour i)) (loopOf (postTour H₁ p₁.tour i)) ≤ ε / 8) :
    roundFullTest (q₀, q₁) L ε r := by
  have ha₀ (z : sourceClosedSide x false) :
      dist (q₀.chart (r.2.2.1 false) z) (p₀.chart (r.2.2.1 false) z) < ε / 8 := by
    rw [q₀.chart_eq he₀, p₀.chart_eq he₀]
    exact hg₀ z.val
  have ha₁ (z : sourceClosedSide x true) :
      dist (q₁.chart (r.2.2.1 true) z) (p₁.chart (r.2.2.1 true) z) < ε / 8 := by
    rw [q₁.chart_eq he₁, p₁.chart_eq he₁]
    exact hg₁ z.val
  have hb : ε / 8 + 2 * (ε / 8) ≤ ε := by linarith
  refine ⟨⟨roundFlagsBound_mono hb (roundFlagsBound_approx
    (roundFlagsBound_of_side p₀ H₀ he₀ hS₀ h.side₀) (fun z => (ha₀ z).le)),
    roundFlagsBound_mono hb (roundFlagsBound_approx
      (roundFlagsBound_of_side p₁ H₁ he₁ hS₁ h.side₁) (fun z => (ha₁ z).le)),
    roundSeamBound_mono hb (roundSeamBound_approx
      (roundSeamBound_of_seamed p₀ p₁ H₀ H₁ he₀ he₁ h)
      (fun z => (ha₀ z).le) (fun z => (ha₁ z).le)), ?_⟩, ?_, ?_⟩
  · have hd := roundAreaDistance_approx r (by positivity : 0 < ε / 8) ha₀ ha₁
    have hp := roundAreaDistance_of_seamed hr p₀ p₁ H₀ H₁ he₀ he₁ hS₀ (by positivity) h
    apply (hd.trans (add_le_add le_rfl hp)).trans_lt
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ ε / 8) (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)
  · apply roundLoopsTest_mono hb
    apply roundLoopsTest_approx (by positivity : 0 < ε / 8)
      ((roundLoopsTest_iff p₀ hr hL H₀ he₀ hS₀ _).2 h.side₀.loops)
    intro i hi
    rw [RoundPlacement.readTour, dif_pos hi, RoundPlacement.readTour, dif_pos hi,
      q₀.chartTour_eq i hi he₀, p₀.chartTour_eq i hi he₀]
    exact ht₀ i
  · apply roundLoopsTest_mono hb
    apply roundLoopsTest_approx (by positivity : 0 < ε / 8)
      ((roundLoopsTest_iff p₁ hr hL H₁ he₁ hS₁ _).2 h.side₁.loops)
    intro i hi
    rw [RoundPlacement.readTour, dif_pos hi, RoundPlacement.readTour, dif_pos hi,
      q₁.chartTour_eq i hi he₁, p₁.chartTour_eq i hi he₁]
    exact ht₁ i

#print axioms roundFullTest_of_approx
end CriticalFK.P495
