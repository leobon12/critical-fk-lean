import CriticalFK.P495RoundGeometry

/-! P746 (draft of P495, checked): every successful Borel test supplies simultaneous geometric witnesses. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P746
open P495
open S48 S09 S08 ST3

theorem roundFlags_to_side {x : FiniteMarked} {r : CutRecord} {side : Bool}
    (p : RoundPlacement x side) (H : Sphere ≃ₜ Sphere)
    (he : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, H (OnePoint.some z) = closureExtension (r.2.2.1 side) z)
    (hS : H '' closedDisc = recordClosedSide r side) {ε δ : ℝ} (hεδ : ε < δ)
    (hf : roundFlagsBound p ε (r.2.2.1 side)) :
    ∀ t u v, (p.place.trans H) (ST1.flagInclusion _ t u) ∈ recordClosedSide r side →
      (p.place.trans H) (ST1.flagInclusion _ t v) ∈ recordClosedSide r side →
      dist ((p.place.trans H) (ST1.flagInclusion _ t u)) ((p.place.trans H) (ST1.flagInclusion _ t v)) < δ := by
  intro t u v hu hv
  have hu' := (p.post_closed_iff H hS _).1 hu
  have hv' := (p.post_closed_iff H hS _).1 hv
  have hh := hf t ⟨u, hu'⟩ ⟨v, hv'⟩
  rw [p.chart_eq he, p.chart_eq he] at hh
  exact hh.trans_lt hεδ

theorem roundFullTest_witness {x : FiniteMarked} {r : CutRecord} (hr : RecordGood r)
    {L : ST2.State × Loop → ℝ}
    (hL : ∀ j : Occurrence r.1.2.1, L (r.1.1, occurrenceLoop j) = intrinsicLength r.1.1 (occurrenceLoop j))
    (p : RoundPlacement x false × RoundPlacement x true)
    {ε : ℝ} (hε : 0 < ε) (hsmall : 3 * ε ≤ 1) (ht : roundFullTest p L ε r) :
    ∃ G₀ G₁ η₀ η₁, Seamed (20 * ε) x r G₀ G₁ η₀ η₁ ∧
      ∀ z y, dist (roundColored p.1 p.2 r.2.2.1 z) (coloredTarget (readableClosedSide r) y) < 3 * ε →
        pointNear (20 * ε) r G₀ G₁ (z, y) := by
  obtain ⟨H₀, hp₀, he₀, hr₀, ho₀, hS₀, -⟩ := record_chart_closed hr false
  obtain ⟨H₁, hp₁, he₁, hr₁, ho₁, hS₁, -⟩ := record_chart_closed hr true
  have hR₀ := p.1.post_rim H₀ hr₀
  have hR₁ := p.2.post_rim H₁ hr₁
  have hb₀ := p.1.post_blue hr H₀ ho₀ hS₀
  have hb₁ := p.2.post_blue hr H₁ ho₁ hS₁
  have hsame := closed_same_of_blue hr (p.1.place.trans H₀) (p.2.place.trans H₁) hb₀ hb₁
  obtain ⟨ha₀, ha₁⟩ := round_test_area hr p.1 p.2 H₀ H₁ he₀ he₁ hS₀ hR₀
    (hsame true) hε hsmall ht.1.2.2.2
  have hs : ∀ z ∈ P191.sourceTrace x.1 x.2.1,
      dist ((p.1.place.trans H₀) z) ((p.2.place.trans H₁) z) ≤ ε := by
    intro z hz
    have hh := ht.1.2.2.1 ⟨z, hz⟩
    rw [p.1.chart_eq he₀, p.2.chart_eq he₁] at hh
    exact hh
  have he20 : ε < 20 * ε := by linarith
  have hd20 : 3 * ε ≤ 20 * ε := by linarith
  have ha20 : 4 * ε ≤ 20 * ε := by linarith
  have hside₀ : BareSideNear (20 * ε) x r (recordClosedSide r false)
      (p.1.place.trans H₀) (postTour H₀ p.1.tour) := by
    refine ⟨roundFlags_to_side p.1 H₀ he₀ hS₀ he20 ht.1.1, ?_, ?_⟩
    · intro A hA
      exact (ha₀ A hA).trans (add_le_add
        (measure_mono (inter_subset_inter_left _ (Metric.thickening_mono hd20 A)))
        (ENNReal.ofReal_le_ofReal ha20))
    · exact (roundLoopsTest_iff p.1 hr hL H₀ he₀ hS₀ _).1
        (roundLoopsTest_mono he20.le ht.2.1)
  have hside₁ : BareSideNear (20 * ε) x r (recordClosedSide r true)
      (p.2.place.trans H₁) (postTour H₁ p.2.tour) := by
    refine ⟨roundFlags_to_side p.2 H₁ he₁ hS₁ he20 ht.1.2.1, ?_, ?_⟩
    · intro A hA
      exact (ha₁ A hA).trans (add_le_add
        (measure_mono (inter_subset_inter_left _ (Metric.thickening_mono hd20 A)))
        (ENNReal.ofReal_le_ofReal ha20))
    · exact (roundLoopsTest_iff p.2 hr hL H₁ he₁ hS₁ _).1
        (roundLoopsTest_mono he20.le ht.2.2)
  refine ⟨p.1.place.trans H₀, p.2.place.trans H₁, postTour H₀ p.1.tour, postTour H₁ p.2.tour,
    ⟨placed_post p.1.placed hp₀, placed_post p.2.placed hp₁, hR₀, hR₁, hb₀, hb₁,
      fun z hz => (hs z hz).trans_lt he20, hside₀, hside₁⟩, ?_⟩
  intro z y hdist
  rw [roundColored_eq p.1 p.2 H₀ H₁ he₀ he₁ hS₀, readableClosedSide_eq hr] at hdist
  have hd : dist (splitMap (recordClosedSide r false) (p.1.place.trans H₀) (p.2.place.trans H₁) z) y < 3 * ε :=
    (le_max_left _ _).trans_lt hdist
  have hh := splitMap_near (hsame true) (by positivity : 0 < 2 * ε) (by positivity : 0 ≤ 3 * ε)
    (fun u hu₀ hu₁ => by
      have hu : (p.1.place.trans H₀) u ∈ r.1.2.2.1.trace := by
        rw [← recordClosedSide_inter hr]
        exact ⟨hu₀, hu₁⟩
      rw [← hR₀] at hu
      have hu' := (p.1.place.trans H₀).injective.mem_set_image.1 hu
      exact (hs u hu').trans_lt (by linarith : ε < 2 * ε)) hd
  exact ⟨fun h => (hh.1 h).trans_le (by linarith), fun h => (hh.2 h).trans_le (by linarith)⟩

#print axioms roundFullTest_witness
end CriticalFK.P746
