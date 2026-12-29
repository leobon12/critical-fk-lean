import CriticalFK.S19StatementsGeometry

/-! Two corners of one face are joined along the boundary of the face. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P388
open ST1

/-- The two vertices are joined by a walk of at most `m` primal edges. -/
def Joined {n : ℕ+} (σ : Rotation n) (m : ℕ) (u v : Vertex σ) : Prop :=
  ∃ w : (primalGraph σ).Walk u v, w.length ≤ m

theorem Joined.trans {n : ℕ+} {σ : Rotation n} {l m : ℕ} {u v w : Vertex σ}
    (h : Joined σ l u v) (h' : Joined σ m v w) : Joined σ (l + m) u w := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨p.append q, by rw [SimpleGraph.Walk.length_append]; omega⟩

theorem Joined.symm {n : ℕ+} {σ : Rotation n} {l : ℕ} {u v : Vertex σ}
    (h : Joined σ l u v) : Joined σ l v u := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, by rwa [SimpleGraph.Walk.length_reverse]⟩

theorem joined_step {n : ℕ+} (σ : Rotation n) (a : Dart n) :
    Joined σ 1 ((vertexGraph σ).connectedComponentMk a)
      ((vertexGraph σ).connectedComponentMk (faceRotation σ a)) := by
  have h1 : (vertexGraph σ).connectedComponentMk (faceRotation σ a) =
      (vertexGraph σ).connectedComponentMk (edgeFlip n a) := by
    have h2 : σ (faceRotation σ a) = edgeFlip n a := σ.apply_symm_apply _
    by_cases h : faceRotation σ a = edgeFlip n a
    · rw [h]
    · exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ⟨h, Or.inl h2⟩)
  rw [h1]
  by_cases h : (vertexGraph σ).connectedComponentMk a =
      (vertexGraph σ).connectedComponentMk (edgeFlip n a)
  · rw [← h]; exact ⟨.nil, by simp⟩
  · exact ⟨SimpleGraph.Adj.toWalk (show (primalGraph σ).Adj _ _ from
      ⟨h, Or.inl ⟨a, rfl, rfl⟩⟩), by simp⟩

theorem joined_walk {n : ℕ+} (σ : Rotation n) {a b : Dart n}
    (p : (vertexGraph (faceRotation σ)).Walk a b) :
    Joined σ p.length ((vertexGraph σ).connectedComponentMk a)
      ((vertexGraph σ).connectedComponentMk b) := by
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | @cons u v w h p ih =>
    have h1 : Joined σ 1 ((vertexGraph σ).connectedComponentMk u)
        ((vertexGraph σ).connectedComponentMk v) := by
      rcases h.2 with h | h
      · rw [← h]; exact joined_step σ u
      · rw [← h]; exact (joined_step σ v).symm
    have h2 := h1.trans ih
    rwa [SimpleGraph.Walk.length_cons, add_comm]

theorem joined_face {n : ℕ+} (σ : Rotation n) (D : ℕ)
    (hD : ∀ a, S19.incidenceDegree (faceRotation σ) a ≤ D) {a b : Dart n}
    (h : (vertexGraph (faceRotation σ)).connectedComponentMk a =
      (vertexGraph (faceRotation σ)).connectedComponentMk b) :
    Joined σ D ((vertexGraph σ).connectedComponentMk a)
      ((vertexGraph σ).connectedComponentMk b) := by
  obtain ⟨p, hp⟩ := (SimpleGraph.ConnectedComponent.exact h).exists_isPath
  have h1 : p.support.toFinset ⊆ Finset.univ.filter fun c =>
      (vertexGraph (faceRotation σ)).connectedComponentMk c =
        (vertexGraph (faceRotation σ)).connectedComponentMk a := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact SimpleGraph.ConnectedComponent.sound
      (p.takeUntil c (List.mem_toFinset.1 hc)).reachable.symm
  have h2 := Finset.card_le_card h1
  rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support] at h2
  have h3 : p.length ≤ D := by
    have h4 := hD a
    unfold S19.incidenceDegree at h4
    refine le_trans (Nat.le_succ _) (h2.trans (le_trans (le_of_eq ?_) h4))
    congr
  obtain ⟨w, hw⟩ := joined_walk σ p
  exact ⟨w, hw.trans h3⟩

theorem LocalPrimalJoins_of : CriticalFK.S19.LocalPrimalJoins := by
  intro n M D hD J
  suffices H : ∀ v : Fin (J + 1) → Dart n,
      (∀ i : Fin J, S03.faceOf M (v i.castSucc) = S03.faceOf M (v i.succ)) →
      Joined M.val (J * D) ((vertexGraph M.val).connectedComponentMk (v 0))
        ((vertexGraph M.val).connectedComponentMk (v (Fin.last J))) by
    intro v hv
    obtain ⟨w, hw⟩ := H v hv
    exact (SimpleGraph.dist_le w).trans hw
  induction J with
  | zero => intro v _; exact ⟨.nil, by simp⟩
  | succ J ih =>
    intro v hv
    have h1 := ih (fun i => v i.castSucc) (fun i => hv i.castSucc)
    have h2 := joined_face M.val D hD (hv (Fin.last J))
    have h3 := h1.trans h2
    rwa [show J * D + D = (J + 1) * D by ring] at h3

#print axioms LocalPrimalJoins_of
end CriticalFK.P388
