import CriticalFK.P73FaceExtraction
import CriticalFK.P73ForwardBoundary
import CriticalFK.P73BridgeCorner

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv SimpleGraph

variable {n : ℕ+}

theorem cluster_insert_reachable (σ : Rotation n) (A : Finset (Edge n)) (r : Dart n)
    (hr : (clusterGraph σ A).Reachable r (edgeFlip n r)) (x y : Dart n) :
    (clusterGraph σ (insert r.1 A)).Reachable x y ↔ (clusterGraph σ A).Reachable x y := by
  refine ⟨?_, cluster_reachable_mono σ (Finset.subset_insert _ _)⟩
  apply graph_transfer
  intro a b hab
  have hedge : ∀ a : Dart n, a.1 ∈ insert r.1 A →
      (clusterGraph σ A).Reachable a (edgeFlip n a) := by
    intro a ha
    rcases Finset.mem_insert.mp ha with ha | ha
    · rcases edge_dart_cases r a ha with rfl | rfl
      · exact hr
      · simpa only [edgeFlip_involutive'] using hr.symm
    · exact cluster_flip σ A a ha
  rcases hab.2 with (h | ⟨hm,h⟩) | (h | ⟨hm,h⟩)
  · subst b; exact cluster_rotate σ A a
  · subst b; exact hedge a hm
  · subst a; exact (cluster_rotate σ A b).symm
  · subst a; exact (hedge b hm).symm

variable {p : ℕ} {T : Decorated n} (h : IsDisk p T)
  {c : Dart n → Bool} (hc : IsColoring T c) (hb : c (root n) = true)
  (L : TriangleLoop T) (hL : faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T L)

include h hc hb hL in
theorem root_flip_cut_cycle : (rootLoopCutPerm T L).SameCycle (root n) (edgeFlip n (root n)) := by
  apply (rootLoopCutPerm_sameCycle h hc hb L hL _ _).mpr
  rw [rootCutLabel_boundary h L c _ rfl, rootCutLabel_ring T L c _ hL, root_base_blue h hc hb]

include h hc hb hL in
theorem root_flip_cut_reachable :
    (clusterGraph T.1.val (rootLoopRemoved T L)ᶜ).Reachable (root n) (edgeFlip n (root n)) :=
  boundary_cycle_reachable_inv _ _ (root_flip_cut_cycle h hc hb L hL)

include h hc hb hL in
theorem rootCut_reachable_iff (x y : Dart n) :
    (clusterGraph T.1.val (rootLoopRemoved T L)ᶜ).Reachable x y ↔
      (clusterGraph T.1.val (loopEdgeSet T L)ᶜ).Reachable x y := by
  have he : insert (root n).1 (rootLoopRemoved T L)ᶜ = (loopEdgeSet T L)ᶜ := by
    rw [rootLoopRemoved_compl, Finset.insert_erase (Finset.mem_compl.mpr (root_not_loopEdgeSet h L))]
  rw [← he]
  exact (cluster_insert_reachable T.1.val (rootLoopRemoved T L)ᶜ (root n)
    (root_flip_cut_reachable h hc hb L hL) x y).symm

include h hc hb hL in
theorem root_component_insert :
    componentEdges T.1.val (loopEdgeSet T L)ᶜ (root n) =
      insert (root n).1 (componentEdges T.1.val (rootLoopRemoved T L)ᶜ (root n)) := by
  ext i
  have hm := mem_componentEdges T.1.val (loopEdgeSet T L)ᶜ (root n) (i,false)
  have hn := mem_componentEdges T.1.val (rootLoopRemoved T L)ᶜ (root n) (i,false)
  rw [hm, Finset.mem_insert, hn, ← rootCut_reachable_iff h hc hb L hL]
  constructor
  · rintro ⟨hi, hr⟩
    by_cases he : i = (root n).1
    · exact Or.inl he
    · exact Or.inr ⟨by simpa [rootLoopRemoved, he] using hi, hr⟩
  · rintro (he | ⟨hi,hr⟩)
    · subst i
      exact ⟨Finset.mem_compl.mpr (root_not_loopEdgeSet h L), .rfl⟩
    · exact ⟨Finset.mem_compl.mpr (fun hm => Finset.mem_compl.mp hi (Finset.mem_insert_of_mem hm)), hr⟩

include h hc hb hL in
theorem other_component_unchanged (a : Dart n)
    (ha : ¬ (clusterGraph T.1.val (rootLoopRemoved T L)ᶜ).Reachable a (root n)) :
    componentEdges T.1.val (loopEdgeSet T L)ᶜ a =
      componentEdges T.1.val (rootLoopRemoved T L)ᶜ a := by
  ext i
  rw [mem_componentEdges T.1.val (loopEdgeSet T L)ᶜ a (i,false),
    mem_componentEdges T.1.val (rootLoopRemoved T L)ᶜ a (i,false),
    ← rootCut_reachable_iff h hc hb L hL]
  constructor
  · rintro ⟨hi, hr⟩
    have he : i ≠ (root n).1 := by
      intro he
      subst i
      exact ha hr
    exact ⟨by simpa [rootLoopRemoved, he] using hi, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨Finset.mem_compl.mpr (fun hm => Finset.mem_compl.mp hi (Finset.mem_insert_of_mem hm)), hr⟩

#print axioms root_component_insert
#print axioms other_component_unchanged
end CriticalFK.P73
