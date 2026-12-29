import CriticalFK.P73LoopSubset

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 SimpleGraph

variable {n : ℕ+}

theorem deleted_edge_components (M : PlanarMap n) (i : Edge n) :
    k M.val ({i} : Finset (Edge n))ᶜ =
      if faceOf M (i, false) = faceOf M (i, true) then 2 else 1 := by
  have hc := planar_complement_components M ({i} : Finset (Edge n))ᶜ
  rw [compl_compl] at hc
  have he := M.property.2
  have ha := Finset.card_add_card_compl ({i} : Finset (Edge n))
  simp only [Finset.card_singleton, Fintype.card_fin] at ha
  by_cases h : faceOf M (i, false) = faceOf M (i, true)
  · have hr : (clusterGraph (faceRotation M.val) ∅).Reachable (i, false) (i, true) := by
      rw [clusterGraph_empty]
      exact ConnectedComponent.eq.mp h
    have hk := k_insert_connected (faceRotation M.val) ∅ i hr
    simp only [k, clusterGraph_empty] at hk
    change k (faceRotation M.val) {i} = vertexCount (faceRotation M.val) at hk
    rw [if_pos h]
    omega
  · have hr : ¬ (clusterGraph (faceRotation M.val) ∅).Reachable (i, false) (i, true) := by
      rw [clusterGraph_empty]
      exact fun hr => h (ConnectedComponent.eq.mpr hr)
    have hk := k_insert_disconnected (faceRotation M.val) ∅ i hr
    simp only [k, clusterGraph_empty] at hk
    change k (faceRotation M.val) {i} + 1 = vertexCount (faceRotation M.val) at hk
    rw [if_neg h]
    omega

theorem bridge_iff_same_face (M : PlanarMap n) (i : Edge n) :
    ¬ (clusterGraph M.val ({i} : Finset (Edge n))ᶜ).Reachable (i, false) (i, true) ↔
      faceOf M (i, false) = faceOf M (i, true) := by
  have hi : insert i ({i} : Finset (Edge n))ᶜ = Finset.univ := by
    ext j
    simp
  have hk := deleted_edge_components M i
  have hu := k_univ_of_connected M.val M.property.1
  constructor
  · intro h
    have hc := k_insert_disconnected M.val ({i} : Finset (Edge n))ᶜ i h
    rw [hi, hu, hk] at hc
    split_ifs at hc with he
    · exact he
    · omega
  · intro h hr
    have hc := k_insert_connected M.val ({i} : Finset (Edge n))ᶜ i hr
    rw [hi, hu, hk, if_pos h] at hc
    omega

theorem root_not_crossed {p : ℕ} {T : Decorated n} (h : IsDisk p T) :
    (root n).1 ∉ T.2 := fun hm => crossed_not_boundary h hm rfl

theorem root_flip_not_crossed {p : ℕ} {T : Decorated n} (h : IsDisk p T) :
    (edgeFlip n (root n)).1 ∉ T.2 := by
  simpa [P70.edgeFlip_apply] using root_not_crossed h

theorem root_triangle {p : ℕ} {T : Decorated n} (h : IsDisk p T)
    (hn : faceOf T.1 (edgeFlip n (root n)) ≠ faceOf T.1 (root n)) :
    faceDegree T.1 (faceOf T.1 (edgeFlip n (root n))) = 3 ∧
    crossedDegree T (faceOf T.1 (edgeFlip n (root n))) = 2 := h.2.2.2.1 _ hn

theorem root_triangle_has_loop {p : ℕ} {T : Decorated n} (h : IsDisk p T)
    (hn : faceOf T.1 (edgeFlip n (root n)) ≠ faceOf T.1 (root n)) :
    ∃! L : TriangleLoop T, faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T L := by
  have hc := (root_triangle h hn).2
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 <
    ((faceDarts T.1 (faceOf T.1 (edgeFlip n (root n)))).filter
      (fun a => a.1 ∈ T.2)).card by change 0 < crossedDegree T _; omega)
  have hcross := (Finset.mem_filter.mp ha).2
  have hface : faceOf T.1 a = faceOf T.1 (edgeFlip n (root n)) := by
    simpa [faceDarts] using (Finset.mem_filter.mp ha).1
  let L := (loopGraph T).connectedComponentMk ⟨a, hcross⟩
  refine ⟨L, (mem_loopFaceSet T L _).mpr ⟨a, hface, hcross, rfl⟩, ?_⟩
  intro L' hL'
  obtain ⟨b, hb, hLb⟩ := (mem_loopFaceSet T L' _).mp hL'
  have hLa := inTriangleLoop_of_face T L' hLb hcross (hb.trans hface.symm)
  exact hLa.choose_spec.symm

#print axioms bridge_iff_same_face
#print axioms root_triangle_has_loop
end CriticalFK.P73
