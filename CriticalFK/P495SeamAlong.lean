import CriticalFK.P495RingClock
import CriticalFK.P495SeamLabels
import CriticalFK.P495PairLimits

/-! P495: the two placements are uniformly close on the marked seam. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P495
open S48 S09 S08 ST3

theorem seam_tolerance_along {r : CutRecord} (hr : RecordGood r)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {x : ℕ → FiniteMarked} {c : ℕ → P191.CutCode}
    (hnear : ∀ ε > 0, ∀ᶠ j in atTop, PairNear ε (n j) (c j) (recordPair r))
    (H₀ H₁ : Sphere ≃ₜ Sphere)
    (h₀ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, H₀ (OnePoint.some z) = closureExtension (r.2.2.1 false) z)
    (h₁ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, H₁ (OnePoint.some z) = closureExtension (r.2.2.1 true) z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ j in atTop, ∀ (u : ℝ) (t : ST1.Flag (x j).1.1) (e), CutDarts (x j) t (c j) e →
      ∀ (F₀ : Frame (codeDisk (c j) false)) (G₀ : Source (x j).1 ≃ₜ Sphere)
        (η₀ : SourceLoop (x j).1 → ParametrizedLoop), Collar (x j) (c j) e false F₀ G₀ η₀ →
      ∀ (F₁ : Frame (codeDisk (c j) true)) (G₁ : Source (x j).1 ≃ₜ Sphere)
        (η₁ : SourceLoop (x j).1 → ParametrizedLoop), Collar (x j) (c j) e true F₁ G₁ η₁ →
      BoundaryNear δ F₀ (sideDisk (recordPair r) false u) →
      BoundaryNear δ F₁ (sideDisk (recordPair r) true (r.2.1.2.2 - u)) →
      (∀ i : Fin ((c j).1.1 + (c j).1.2),
        |(S03.wordRank (c j).2.1 i true : ℝ) / (c j).1.1 - (i : ℝ) / ((c j).1.1 + (c j).1.2 : ℕ)| < δ ∧
        |(S03.wordRank (c j).2.1 i false : ℝ) / (c j).1.2 - (i : ℝ) / ((c j).1.1 + (c j).1.2 : ℕ)| < δ) →
      ∀ z ∈ P191.sourceTrace (x j).1 (x j).2.1, dist ((G₀.trans H₀) z) ((G₁.trans H₁) z) < ε := by
  have hs : 0 < r.2.1.1.1 := hr.valid.1.1
  obtain ⟨a₀, ha₀, hm₀⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous H₀.continuous) (ε / 2) (half_pos hε)
  obtain ⟨a₁, ha₁, hm₁⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous H₁.continuous) (ε / 2) (half_pos hε)
  obtain ⟨δ₀, hd₀, K₀, hb₀⟩ := ring_point_clock_near (hr.regular false) ha₀
  obtain ⟨δ₁, hd₁, K₁, hb₁⟩ := ring_point_clock_near (hr.regular true) ha₁
  refine ⟨min δ₀ δ₁, lt_min hd₀ hd₁, ?_⟩
  filter_upwards [(pair_perimeter_top hn hs hnear false).eventually (eventually_ge_atTop K₀),
    (pair_perimeter_top hn hs hnear true).eventually (eventually_ge_atTop K₁)]
    with j hj₀ hj₁ u t e hcut F₀ G₀ η₀ hc₀ F₁ G₁ η₁ hc₁ hbd₀ hbd₁ hrank z hz
  obtain ⟨v, hv, s, rfl⟩ := hz
  obtain ⟨⟨i, b⟩, he⟩ := ((cut_dart_regions hcut).1 v).mp hv
  have hp₀ : G₀ (ST1.flagInclusion _ v (ST1.segmentPoint (ST1.representative (x j).1.2.1).2 v s)) ∈ closedDisc := by
    apply Set.image_mono Metric.sphere_subset_closedBall
    rw [← hc₀.2.2.1]
    exact ⟨_, ⟨v, hv, s, rfl⟩, rfl⟩
  have hp₁ : G₁ (ST1.flagInclusion _ v (ST1.segmentPoint (ST1.representative (x j).1.2.1).2 v s)) ∈ closedDisc := by
    apply Set.image_mono Metric.sphere_subset_closedBall
    rw [← hc₁.2.2.1]
    exact ⟨_, ⟨v, hv, s, rfl⟩, rfl⟩
  have hbd₀' : BoundaryNear δ₀ F₀ (rerootDisk (sideDisk (recordPair r) false 0) u) := by
    rw [← sideDisk_eq_reroot hs]
    exact fun i b v hv p hp => (hbd₀ i b v hv p hp).trans_le (min_le_left _ _)
  have hbd₁' : BoundaryNear δ₁ F₁ (rerootDisk (sideDisk (recordPair r) true 0) (r.2.1.2.2 - u)) := by
    rw [← sideDisk_eq_reroot hs]
    exact fun i b v hv p hp => (hbd₁ i b v hv p hp).trans_le (min_le_right _ _)
  have hd₀ := hm₀ (hb₀ u (x j) (c j) e false hj₀ F₀ G₀ η₀ hc₀ hbd₀' i
    ((hrank i).1.trans_le (min_le_left _ _)) v b _ he hp₀)
  have hd₁ := hm₁ (hb₁ (r.2.1.2.2 - u) (x j) (c j) e true hj₁ F₁ G₁ η₁ hc₁ hbd₁' i
    ((hrank i).2.trans_le (min_le_right _ _)) v b _ he hp₁)
  rw [← sideDisk_eq_reroot hs] at hd₀ hd₁
  have heq := record_labels_match hr H₀ H₁ h₀ h₁ u ((i : ℝ) / ((c j).1.1 + (c j).1.2 : ℕ))
  change H₀ (OnePoint.some ((sideDisk (recordPair r) false u).label (ringClock (c j) false i))) = _ at heq
  have heq' : H₀ (OnePoint.some ((sideDisk (recordPair r) false u).label (ringClock (c j) false i))) =
      H₁ (OnePoint.some ((sideDisk (recordPair r) true (r.2.1.2.2 - u)).label (ringClock (c j) true i))) := by
    simpa only [ringClock, ↓reduceIte, neg_div] using heq
  rw [← heq'] at hd₁
  have hh := dist_triangle (H₀ (G₀ (ST1.flagInclusion _ v (ST1.segmentPoint (ST1.representative (x j).1.2.1).2 v s))))
    (H₀ (OnePoint.some ((sideDisk (recordPair r) false u).label (ringClock (c j) false i))))
    (H₁ (G₁ (ST1.flagInclusion _ v (ST1.segmentPoint (ST1.representative (x j).1.2.1).2 v s))))
  rw [dist_comm] at hd₁
  change dist (H₀ (G₀ _)) (H₁ (G₁ _)) < ε
  linarith

#print axioms seam_tolerance_along
end CriticalFK.P495
