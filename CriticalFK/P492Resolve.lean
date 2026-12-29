import CriticalFK.P492NearMono

/-! Small unresolved cells can be removed from the spatial clauses without
changing the frame. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P492
open S48

theorem insideOne_dist {ε η : ℝ} {K : Set (Set ℂ)} {S : Set ST3.Sphere}
    (hdiam : ∀ C ∈ K, ∀ u ∈ C, ∀ v ∈ C,
      dist (OnePoint.some u : ST3.Sphere) (OnePoint.some v) ≤ η)
    (h : InsideOne ε K S) {x y : ST3.Sphere} (hx : x ∈ S) (hy : y ∈ S) :
    dist x y < 2 * ε + η := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨u, hu, hxu⟩ := h x hx
  obtain ⟨v, hv, hyv⟩ := h y hy
  have hmid := hdiam C hC u hu v hv
  have htri := dist_triangle4 x (OnePoint.some u) (OnePoint.some v) y
  rw [dist_comm (OnePoint.some v) y] at htri
  linarith

theorem spatial_resolve {D : S08.Filling} {F : Frame D} {y : LoopDisk}
    {K : Set (Set ℂ)} {ε δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hε : 2 * δ + η < ε)
    (hdiam : ∀ C ∈ K, ∀ u ∈ C, ∀ v ∈ C,
      dist (OnePoint.some u : ST3.Sphere) (OnePoint.some v) ≤ η)
    (h : SpatialNear δ K F y) : SpatialNear ε ∅ F y := by
  have hδε : δ < ε := by linarith
  refine ⟨fun i s t ht p hp => (h.1 i s t ht p hp).trans hδε, ?_, ?_⟩
  · intro t
    apply Or.inl
    intro p q hp hq
    rcases h.2.1 t with hs | hs
    · exact (hs p q hp hq).trans hδε
    · exact (insideOne_dist hdiam hs ⟨mem_range_self p, hp⟩ ⟨mem_range_self q, hq⟩).trans hε
  · obtain ⟨A, B, e, hc, hm, hl, hr⟩ := h.2.2
    refine ⟨A, B, e, hc, fun i => ⟨(hm i).1.trans hδε, (hm i).2.1.trans hδε,
      (hm i).2.2.trans hδε⟩, ?_, ?_⟩
    · intro i hi hci
      apply Or.inl
      rcases hl i hi hci with hs | hs
      · exact hs.trans hδε
      · change Metric.diam (ST3.loopOf (F.tour i)).trace < ε
        rw [ST3.trace_loopOf]
        apply lt_of_le_of_lt _ hε
        apply Metric.diam_le_of_forall_dist_le (by linarith : 0 ≤ 2 * δ + η)
        intro x hx z hz
        exact (insideOne_dist hdiam hs hx hz).le
    · intro i hi
      apply Or.inl
      rcases hr i hi with hs | hs
      · exact hs.trans hδε
      · apply lt_of_le_of_lt _ hε
        apply Metric.diam_le_of_forall_dist_le (by linarith : 0 ≤ 2 * δ + η)
        intro x hx z hz
        exact (insideOne_dist hdiam hs hx hz).le

#print axioms spatial_resolve
end CriticalFK.P492
