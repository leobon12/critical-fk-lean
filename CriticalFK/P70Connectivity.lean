import CriticalFK.P70Labels

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

def tutteMapGraph {n : ℕ+} (M : Decorated n) : SimpleGraph (TutteSide M) :=
  relationGraph (fun a b => tutteRotate M a = b ∨ tutteFlip M a = b)

theorem tutteMap_rotate {n : ℕ+} (M : Decorated n) (a : TutteSide M) :
    (tutteMapGraph M).Reachable a (tutteRotate M a) := by
  by_cases h : a = tutteRotate M a
  · rw [← h]
  · exact SimpleGraph.Adj.reachable ⟨h, Or.inl (Or.inl rfl)⟩

theorem tutteMap_flip {n : ℕ+} (M : Decorated n) (a : TutteSide M) :
    (tutteMapGraph M).Reachable a (tutteFlip M a) := by
  exact SimpleGraph.Adj.reachable ⟨(tutteFlip_ne M a).symm, Or.inl (Or.inr rfl)⟩

theorem tutteMap_next {n : ℕ+} (M : Decorated n) (a : TutteSide M) :
    (tutteMapGraph M).Reachable a (tutteNext M a) := by
  have h := (tutteMap_rotate M (tutteNext M a)).symm
  rw [tutteRotate_apply, tutteNext_cube] at h
  exact (tutteMap_flip M a).trans h

theorem tutteMap_of_face {n : ℕ+} (M : Decorated n) {a b : TutteSide M}
    (h : (tutteFaceGraph M).Reachable a b) : (tutteMapGraph M).Reachable a b := by
  apply reachable_map (tutteFaceGraph M) (tutteMapGraph M) id _ h
  intro a b hab
  rcases hab.2 with hab | hab
  · subst b; exact tutteMap_next M a
  · subst a; exact (tutteMap_next M b).symm

theorem tutteMap_of_vertex {n : ℕ+} (M : Decorated n) {a b : TutteSide M}
    (h : (tutteVertexGraph M).Reachable a b) : (tutteMapGraph M).Reachable a b := by
  apply reachable_map (tutteVertexGraph M) (tutteMapGraph M) id _ h
  intro a b hab
  rcases hab.2 with hab | hab
  · subst b; exact tutteMap_rotate M a
  · subst a; exact (tutteMap_rotate M b).symm

theorem tutteMap_to_base {n : ℕ+} (M : Decorated n) (t : Flag n) :
    (tutteMapGraph M).Reachable (.inl t) (.inr (triangleOf M t)) :=
  tutteMap_of_face M (tutteFace_to_base M (.inl t))

theorem tutteMap_seam {n : ℕ+} (M : Decorated n) (t : Flag n) :
    (tutteMapGraph M).Reachable (.inl t) (.inl (seam M t)) := by
  apply tutteMap_of_face
  exact (tutteFace_reachable_iff M _ _).mpr (triangleOf_seam M t).symm

theorem triangleOf_otherSeam_seam {n : ℕ+} (M : Decorated n) (t : Flag n) :
    triangleOf M (otherSeam M (seam M t)) = triangleOf M (otherSeam M t) := by
  rw [otherSeam_seam, ← seam_otherSeam, triangleOf_seam]

theorem tutteFlip_triangleOf {n : ℕ+} (M : Decorated n) (t : Flag n) :
    tutteFlip M (.inr (triangleOf M t)) = .inr (triangleOf M (otherSeam M t)) := by
  change Sum.inr (triangleOf M (otherSeam M (triangleFlag M (triangleOf M t)))) = _
  by_cases ht : firstFlag M t
  · rw [triangleFlag_of_first M t ht]
  · rw [triangleFlag_of_second M t ht, triangleOf_otherSeam_seam]

theorem tutteMap_otherSeam {n : ℕ+} (M : Decorated n) (t : Flag n) :
    (tutteMapGraph M).Reachable (.inl t) (.inl (otherSeam M t)) := by
  have h := tutteMap_flip M (.inr (triangleOf M t))
  rw [tutteFlip_triangleOf] at h
  exact (tutteMap_to_base M t).trans (h.trans (tutteMap_to_base M (otherSeam M t)).symm)

theorem tutteMap_original_edge {n : ℕ+} (M : Decorated n) (t : Flag n) :
    (tutteMapGraph M).Reachable (.inl t) (.inl (edgeFlip n t.1, t.2)) := by
  have h := (tutteMap_seam M t).trans (tutteMap_otherSeam M (seam M t))
  rwa [otherSeam_seam] at h

theorem tutteMap_blue_path {n : ℕ+} (M : Decorated n) (d e : Dart n) :
    (tutteMapGraph M).Reachable (.inl (d, false)) (.inl (e, false)) := by
  apply reachable_map (clusterGraph M.1.val Finset.univ) (tutteMapGraph M)
    (fun a => .inl (a, false)) _ (M.1.property.1 d e)
  intro a b hab
  rcases hab.2 with (hab | ⟨_, hab⟩) | (hab | ⟨_, hab⟩)
  · subst b; exact tutteMap_of_vertex M (tutteVertex_blue_step M a)
  · subst b; exact tutteMap_original_edge M (a, false)
  · subst a; exact (tutteMap_of_vertex M (tutteVertex_blue_step M b)).symm
  · subst a; exact (tutteMap_original_edge M (b, false)).symm

theorem tutteMap_flag_to_blue {n : ℕ+} (M : Decorated n) (t : Flag n) :
    ∃ d : Dart n, (tutteMapGraph M).Reachable (.inl t) (.inl (d, false)) := by
  rcases t with ⟨d, b⟩
  cases b
  · exact ⟨d, .rfl⟩
  · refine ⟨M.1.val.symm d, ?_⟩
    simpa only [tutteFlip, across_one, ↓reduceIte] using tutteMap_flip M (.inl (d, true))

theorem tutteMap_connected {n : ℕ+} (M : Decorated n) (a b : TutteSide M) :
    (tutteMapGraph M).Reachable a b := by
  obtain ⟨d, hd⟩ := tutteMap_flag_to_blue M (sideAnchor M a)
  obtain ⟨e, he⟩ := tutteMap_flag_to_blue M (sideAnchor M b)
  exact ((tutteMap_of_vertex M (tutteVertex_anchor M a)).trans hd).trans
    ((tutteMap_blue_path M d e).trans
      ((tutteMap_of_vertex M (tutteVertex_anchor M b)).trans he).symm)

#print axioms tutteMap_connected
end CriticalFK.P70
