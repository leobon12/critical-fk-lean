import CriticalFK.P1817Limit

/-! P1817: the first mark has the other colour in the dual map, from some size on. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1817
open I01 ST3 S09 P539 P705

variable {z : ℕ → PalmSample} {S : SphereMarked} {H : ∀ j, Source (markOf (z j)).1 ≃ₜ ST3.Sphere}

/-- The central loop of a map as a set. -/
def ringOf (z : PalmSample) : Set (Source (markOf z).1) :=
  ST1.interfaceTrace (ST1.representative (markOf z).1.2.1).1.val (ST1.representative (markOf z).1.2.1).2 (markOf z).2.1

/-- A component of the complement of the central loop is one of the two sides. -/
theorem component_side {z : PalmSample} {H : Source (markOf z).1 ≃ₜ ST3.Sphere} {η : ParametrizedLoop} (h : Runs z H η)
    (hi : (OnePoint.infty : ST3.Sphere) ∉ (loopOf η).trace) {p : Source (markOf z).1} (hp : p ∉ ringOf z) :
    ∃ c, ∀ q, q ∈ connectedComponentIn (ringOf z)ᶜ p ↔ H q ∈ S08.sideDomain (loopOf η) c := by
  have hs : (loopOf η).IsSimple := ⟨η, rfl, h.1⟩
  have h2 := P495.sideDomains_twoSides hs hi
  have hT : (loopOf η).trace = H '' ringOf z := (trace_loopOf η).trans h.2
  have h3 : H '' connectedComponentIn (ringOf z)ᶜ p = connectedComponentIn (loopOf η).traceᶜ (H p) := by
    rw [H.image_connectedComponentIn (show p ∈ (ringOf z)ᶜ from hp), image_compl_eq H.bijective, hT]
  have h4 : H p ∉ (loopOf η).trace := by
    rw [hT]; exact fun h5 => hp ((H.injective.mem_set_image).1 h5)
  obtain ⟨c, hc⟩ := side_exists hs hi h4
  refine ⟨c, fun q => ?_⟩
  rw [← H.injective.mem_set_image, h3]
  cases c
  · rw [h2.compA hc]
  · rw [h2.symm.compA hc]

/-- **The colour changes.** -/
theorem colour_flips (h : Seen z S H) (hG : GoodMarked S) : ∀ᶠ j in atTop, (FirstBlue (P1817.dual (z j)) ↔ ¬ FirstBlue (z j)) := by
  obtain ⟨η, h1, h2⟩ := h.central
  obtain ⟨hs, ⟨i, hi⟩, -⟩ := hG
  have h3 := hs.2 i
  rw [hi] at h3
  have hl : Tendsto (fun j => loopOf (η j)) atTop (𝓝 S.2.1) := tendsto_iff_dist_tendsto_zero.2 h2
  obtain ⟨b, hb⟩ := side_exists h3.1 h3.2.1 h3.2.2.1
  let m : ∀ j, Source (markOf (z j)).1 := fun j => (z j).2.1.1.2.val 0
  let m' : ∀ j, Source (markOf (z j)).1 := fun j => (mir (z j)).bend.symm ((mir (z j)).conf (m j))
  have hm : Tendsto (fun j => H j (m j)) atTop (𝓝 (S.1.2 0)) := h.marks 0
  have hm' : Tendsto (fun j => H j (m' j)) atTop (𝓝 (S.1.2 0)) := by
    rw [Metric.tendsto_nhds] at hm ⊢
    intro ε hε
    filter_upwards [hm (ε / 2) (half_pos hε), shift_near h.mesh (half_pos hε)] with j h4 h5
    have h6 := h5 (m' j)
    have e : (mir (z j)).conf.symm ((mir (z j)).bend (m' j)) = m j :=
      (congrArg (mir (z j)).conf.symm ((mir (z j)).bend.apply_symm_apply _)).trans ((mir (z j)).conf.symm_apply_apply _)
    rw [e, dist_comm] at h6
    linarith [dist_triangle (H j (m' j)) (H j (m j)) (S.1.2 0)]
  filter_upwards [hl.eventually (P191.trace_open_plane.mem_nhds h3.2.1), mark_side h3.1 h3.2.1 (fun j => (h1 j).1) hl hm hb,
    mark_side h3.1 h3.2.1 (fun j => (h1 j).1) hl hm' hb] with j k1 k2 k3
  have hsj : (loopOf (η j)).IsSimple := ⟨η j, rfl, (h1 j).1⟩
  obtain ⟨u, hu, hB⟩ := (mir (z j)).blueSide (markedLoop (z j)).loop
  obtain ⟨r1, r2⟩ := red_corner (z j).2.1.1.1 (markedLoop (z j)).loop u hu
  obtain ⟨c, hc⟩ := component_side (h1 j) k1 (p := ST1.flagInclusion _ (markedLoop (z j)).loop.out (ST1.triangleCorner 0))
    (corner_off _ _ _)
  obtain ⟨d, hd⟩ := component_side (h1 j) k1 (p := ST1.flagInclusion _ u (ST1.triangleCorner 2)) r1
  have hcd : c ≠ d := by
    rintro rfl
    exact r2 ((hc _).2 ((hd _).1 (mem_connectedComponentIn r1)))
  have e1 : FirstBlue (z j) ↔ b = c := (hc (m j)).trans (side_unique hsj k1 k2)
  have e2 : FirstBlue (P1817.dual (z j)) ↔ b = d := by
    refine Iff.trans ?_ ((hd (m' j)).trans (side_unique hsj k1 k3))
    have e3 : S03.blueSide (ST1.representative (markedLoop (P1817.dual (z j))).map) (markedLoop (P1817.dual (z j))).loop =
        (mir (z j)).bend '' connectedComponentIn (ringOf (z j))ᶜ (ST1.flagInclusion _ u (ST1.triangleCorner 2)) :=
      (congrArg (fun L => S03.blueSide (ST1.representative (dualClass (z j).2.1.1.1)) L) (dual_loop (z j))).trans hB
    refine (Iff.of_eq (congrArg (fun T => (mir (z j)).conf (m j) ∈ T) e3)).trans ?_
    refine Iff.trans ?_ ((mir (z j)).bend.injective.mem_set_image)
    exact Iff.of_eq (congrArg (· ∈ _) ((mir (z j)).bend.apply_symm_apply _).symm)
  rw [e1, e2]
  revert hcd
  cases b <;> cases c <;> cases d <;> simp

end CriticalFK.P1817
