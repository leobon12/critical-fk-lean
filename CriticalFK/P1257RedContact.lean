import CriticalFK.P1257RedSphere
import CriticalFK.P368Flags
import CriticalFK.P266Geometry

/-! P1257: the contact clause (`U10_10_intersections_real`) for a RED boundary: two separators whose
real traces meet have vertices at red distance at most one. Input: the cap point is not in the closed disk. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1257.Red
open ST1
open I01

/-! The first three lemmas are copied from `P507Edges`, whose compiled file is missing. -/

theorem origin_rotate {n : ℕ+} (σ : Rotation n) (a : Dart n) :
    (vertexGraph σ).connectedComponentMk (σ a) =
      (vertexGraph σ).connectedComponentMk a := by
  by_cases h : a = σ a
  · rw [← h]
  · exact (SimpleGraph.ConnectedComponent.sound
      (SimpleGraph.Adj.reachable (show (vertexGraph σ).Adj a (σ a) from
        ⟨h, Or.inl rfl⟩))).symm

theorem origin_across_one {n : ℕ+} (σ : Rotation n) (t : Flag n) :
    (vertexGraph σ).connectedComponentMk (across σ 1 t).1 =
      (vertexGraph σ).connectedComponentMk t.1 := by
  rcases t with ⟨a,b⟩
  cases b
  · simpa [across] using origin_rotate σ a
  · simpa [across] using (origin_rotate σ (σ.symm a)).symm

theorem origin_chain {n : ℕ+} (σ : Rotation n) {p : Triangle}
    (hp : barycentric p 0 ≠ 0) {t t' : Flag n} (h : P368.Chain σ p t t') :
    (vertexGraph σ).connectedComponentMk t.1 =
      (vertexGraph σ).connectedComponentMk t'.1 := by
  induction h with
  | rel t t' h =>
    obtain ⟨i,hi,rfl⟩ := h
    fin_cases i
    · exact (hp hi).elim
    · exact (origin_across_one σ t).symm
    · simp [across]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

section
variable {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D) (ell : ℝ)

/-- The half edge at a primal vertex starts at this vertex. -/
theorem half_start (d : Dart (ST4.size J.index)) :
    S19.halfEdgePoint J.sample d 0 = J.place (bluePoint (representative J.sample.1) d) := by
  unfold S19.halfEdgePoint JoinedDisk.place bluePoint
  congr 2

/-- Two half edges with a common point: the same primal vertex or the same primal edge. -/
theorem half_cases {n : ℕ} (s : ST1.Sample (ST4.size n)) {a b : Dart (ST4.size n)} {z : Sphere}
    (ha : z ∈ range (S19.halfEdgePoint s a)) (hb : z ∈ range (S19.halfEdgePoint s b)) :
    S19.origin s a = S19.origin s b ∨ a.1 = b.1 := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  have he := P266.uniformization_injective (representative s.1).1 s.2 (hu.trans hv.symm)
  change flagInclusion _ (a,false) (P368.halfPoint u) =
    flagInclusion _ (b,false) (P368.halfPoint v) at he
  by_cases hp : barycentric (P368.halfPoint u) 0 = 0
  · have hq : barycentric (P368.halfPoint u) 1 ≠ 0 := by
      have h0 : (1:ℝ) - u - 0 = 0 := hp
      change (u:ℝ) ≠ 0
      intro h1; linarith
    rcases P368.vertex_or_same_edge (representative s.1).1.val
      (show barycentric (P368.halfPoint u) 2 = 0 by rfl) he with hh | hh
    · have eqp := (P368.chain_of_eq _ hh).1
      have : barycentric (P368.halfPoint u) 1 = 0 := by
        rw [eqp]; simp [triangleCorner,barycentric]
      exact (hq this).elim
    · exact .inr hh
  · exact .inl (origin_chain (representative s.1).1.val hp (P368.chain_of_eq _ he).2)

/-- A half edge of a separator step which contains `z` and starts at a site of the step. -/
theorem step_half {u v : ℕ} (h : siteAdjacent J.sample u v) {z : Sphere}
    (hz : z ∈ siteEdgeTrace J.sample u v) :
    ∃ w, (w = u ∨ w = v) ∧ w < 4*(J.index+1) ∧ ∃ a : Dart (ST4.size J.index),
      z ∈ range (S19.halfEdgePoint J.sample a) ∧ siteOrigin J.sample w = S19.origin J.sample a ∧
      range (S19.halfEdgePoint J.sample a) ⊆ siteEdgeTrace J.sample u v := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold siteEdgeTrace at hz ⊢
  by_cases mu : siteMidpoint u = true
  · simp only [mu, ite_true] at hz ⊢
    exact ⟨u, .inl rfl, h1, siteDart _ u, hz, rfl, subset_rfl⟩
  · have mu : siteMidpoint u = false := by simpa using mu
    by_cases mv : siteMidpoint v = true
    · simp only [mu, mv, Bool.false_eq_true, ite_false, ite_true] at hz ⊢
      exact ⟨u, .inl rfl, h1, siteDart _ u, hz, rfl, subset_rfl⟩
    · have mv : siteMidpoint v = false := by simpa using mv
      simp only [mu, mv, Bool.false_eq_true, ite_false] at hz h3 ⊢
      rcases hz with hz | hz
      · exact ⟨u, .inl rfl, h1, siteDart _ u, hz, rfl, subset_union_left⟩
      · exact ⟨v, .inr rfl, h2, edgeFlip _ (siteDart _ u), hz, h3.symm, subset_union_right⟩

variable {J}

theorem corner_site {w : ℕ} (hw : w < 4*(J.index+1)) {a : Dart (ST4.size J.index)}
    (h : siteOrigin J.sample w = S19.origin J.sample a) :
    cornerOf J.sample w = bluePoint (representative J.sample.1) a := by
  unfold cornerOf; rw [ite_eq_left hw]; exact blue_eq _ h

/-- **Contact of two steps in the red disk**: at most one. -/
theorem red_edge_contact {K : Set Sphere} (hcap : J.place (capPoint J) ∉ K) {u v a b : ℕ}
    (h : siteAdjacent J.sample u v) (h' : siteAdjacent J.sample a b) {z : Sphere}
    (hz : z ∈ siteEdgeTrace J.sample u v) (hz' : z ∈ siteEdgeTrace J.sample a b)
    (hK : siteEdgeTrace J.sample u v ⊆ K) (hK' : siteEdgeTrace J.sample a b ⊆ K) :
    ∃ w, (w = u ∨ w = v) ∧ ∃ w', (w' = a ∨ w' = b) ∧ redDistance J ell w w' ≤ 1 := by
  obtain ⟨w,hw,hb,d,hd,he,hs⟩ := step_half J h hz
  obtain ⟨w',hw',hb',d',hd',he',hs'⟩ := step_half J h' hz'
  refine ⟨w,hw,w',hw',?_⟩
  have hc : ∀ {x : Dart (ST4.size J.index)}, range (S19.halfEdgePoint J.sample x) ⊆ K →
      bluePoint (representative J.sample.1) x ≠ capPoint J := by
    intro x hx hx'
    exact hcap (hx' ▸ half_start J x ▸ hx ⟨0, rfl⟩)
  have h1 := corner_site hb he
  have h2 := corner_site hb' he'
  rcases half_cases J.sample hd hd' with hh | hh
  · have : cornerOf J.sample w = cornerOf J.sample w' := by rw [h1, h2]; exact blue_eq _ hh
    unfold redDistance
    rw [this, chainDist_self (stepCost_nonneg J ell) (stepCost_self J ell)]
    exact zero_le_one
  · have hx : d = d' ∨ edgeFlip _ d = d' := by
      rcases d with ⟨i,s⟩; rcases d' with ⟨j,t⟩
      dsimp at hh; subst hh
      cases s <;> cases t <;> simp [edgeFlip]
    rcases hx with rfl | rfl
    · unfold redDistance
      rw [h1, h2, chainDist_self (stepCost_nonneg J ell) (stepCost_self J ell)]
      exact zero_le_one
    · exact redDistance_primal J ell ⟨d, h1, h2, h1 ▸ hc (hs.trans hK), h2 ▸ hc (hs'.trans hK')⟩

/-- A point of the real trace lies on a step of the separator, inside the disk. -/
theorem trace_step {coins : ℕ → Bool} {j : ℕ}
    (hv : S19.ValidSeparator (geometryOf J true ell coins) (separatorCandidate J.sample j)) {z : Sphere}
    (hz : z ∈ (separatorCandidate J.sample j).realTrace) :
    ∃ u ∈ (separatorCandidate J.sample j).vertices, ∃ v ∈ (separatorCandidate J.sample j).vertices,
      siteAdjacent J.sample u v ∧ z ∈ siteEdgeTrace J.sample u v ∧
      siteEdgeTrace J.sample u v ⊆ (geometryOf J true ell coins).physical := by
  obtain ⟨-, hch, -, htr, hph, -⟩ := hv
  rw [htr] at hz hph
  obtain ⟨i, hz⟩ := mem_iUnion.1 hz
  obtain ⟨u, hz⟩ := mem_iUnion.1 hz
  obtain ⟨hu, hz⟩ := mem_iUnion.1 hz
  obtain ⟨v, hz⟩ := mem_iUnion.1 hz
  obtain ⟨hw, hz⟩ := mem_iUnion.1 hz
  refine ⟨u, List.mem_of_getElem? hu, v, List.mem_of_getElem? hw, ?_, hz, ?_⟩
  · obtain ⟨h1, h1'⟩ := List.getElem?_eq_some_iff.1 hu
    obtain ⟨h2, h2'⟩ := List.getElem?_eq_some_iff.1 hw
    have := (List.isChain_iff_getElem.1 hch) i.val h2
    rw [h1', h2'] at this
    exact this
  · intro x hx
    exact hph (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨u, mem_iUnion.2 ⟨hu, mem_iUnion.2 ⟨v,
      mem_iUnion.2 ⟨hw, hx⟩⟩⟩⟩⟩)

/-- **Contact for a red disk**: separators whose real traces meet are at distance at most one. -/
theorem red_contact (coins : ℕ → Bool)
    (hcap : J.place (capPoint J) ∉ (geometryOf J true ell coins).physical) {j j' : ℕ}
    (hv : S19.ValidSeparator (geometryOf J true ell coins) (separatorCandidate J.sample j))
    (hv' : S19.ValidSeparator (geometryOf J true ell coins) (separatorCandidate J.sample j'))
    (h : ((separatorCandidate J.sample j).realTrace ∩
      (separatorCandidate J.sample j').realTrace).Nonempty) :
    ∃ u ∈ (separatorCandidate J.sample j).vertices, ∃ v ∈ (separatorCandidate J.sample j').vertices,
      (geometryOf J true ell coins).distance u v ≤ 1 := by
  obtain ⟨z, hz, hz'⟩ := h
  obtain ⟨u, hu, v, hw, ha, hx, hs⟩ := trace_step ell hv hz
  obtain ⟨u', hu', v', hw', ha', hx', hs'⟩ := trace_step ell hv' hz'
  obtain ⟨w, h1, w', h2, h3⟩ := red_edge_contact ell hcap ha ha' hx hx' hs hs'
  refine ⟨w, ?_, w', ?_, h3⟩
  · rcases h1 with rfl | rfl <;> assumption
  · rcases h2 with rfl | rfl <;> assumption

end
end CriticalFK.P1257.Red
#print axioms CriticalFK.P1257.Red.red_contact
