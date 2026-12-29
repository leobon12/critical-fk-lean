import CriticalFK.P73SubmapNormalization

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 SimpleGraph

variable {n : ℕ+}

def componentEdges (σ : Rotation n) (A : Finset (Edge n)) (r : Dart n) : Finset (Edge n) :=
  A.filter (fun i => (clusterGraph σ A).Reachable r (i, false))

theorem mem_componentEdges (σ : Rotation n) (A : Finset (Edge n)) (r a : Dart n) :
    a.1 ∈ componentEdges σ A r ↔ a.1 ∈ A ∧ (clusterGraph σ A).Reachable r a := by
  rcases a with ⟨i, b⟩
  simp only [componentEdges, Finset.mem_filter]
  cases b
  · rfl
  · constructor
    · rintro ⟨hi, hr⟩
      exact ⟨hi, hr.trans (cluster_flip σ A (i, false) hi)⟩
    · rintro ⟨hi, hr⟩
      exact ⟨hi, hr.trans (cluster_flip σ A (i, true) hi)⟩

theorem componentEdges_subset (σ : Rotation n) (A : Finset (Edge n)) (r : Dart n) :
    componentEdges σ A r ⊆ A := Finset.filter_subset _ _

theorem cluster_reachable_mono (σ : Rotation n) {A B : Finset (Edge n)} (hAB : A ⊆ B)
    {a b : Dart n} (h : (clusterGraph σ A).Reachable a b) :
    (clusterGraph σ B).Reachable a b := by
  exact h.mono (by
    intro x y hxy
    exact ⟨hxy.1, hxy.2.elim
      (fun h => Or.inl (h.elim Or.inl (fun h => Or.inr ⟨hAB h.1, h.2⟩)))
      (fun h => Or.inr (h.elim Or.inl (fun h => Or.inr ⟨hAB h.1, h.2⟩)))⟩)

theorem componentEdges_reachable (σ : Rotation n) (A : Finset (Edge n)) (r : Dart n)
    {a b : Dart n} (ha : (clusterGraph σ A).Reachable r a)
    (hab : (clusterGraph σ A).Reachable a b) :
    (clusterGraph σ (componentEdges σ A r)).Reachable a b := by
  apply graph_reachable_map_on (clusterGraph σ A) _ id
    (fun x => (clusterGraph σ A).Reachable r x)
    (fun _ _ h hx => hx.trans h.reachable) _ hab ha
  intro x y hxy hx
  rcases hxy.2 with (hxy | ⟨hm, hxy⟩) | (hxy | ⟨hm, hxy⟩)
  · subst y; exact cluster_rotate _ _ _
  · subst y
    exact cluster_flip _ _ _ ((mem_componentEdges σ A r x).mpr ⟨hm, hx⟩)
  · subst x; exact (cluster_rotate _ _ _).symm
  · subst x
    have hy := hx.trans (cluster_flip σ A y hm).symm
    exact (cluster_flip _ _ _ ((mem_componentEdges σ A r y).mpr ⟨hm, hy⟩)).symm

theorem componentEdges_connected (σ : Rotation n) (A : Finset (Edge n)) (r : Dart n) :
    ∀ a b, (submapGraph σ (componentEdges σ A r)).Reachable a b := by
  intro a b
  apply (submap_reachable_iff σ _ a b).mpr
  have ha := ((mem_componentEdges σ A r a.val).mp a.property).2
  have hb := ((mem_componentEdges σ A r b.val).mp b.property).2
  exact componentEdges_reachable σ A r ha (ha.symm.trans hb)

def componentRoot (σ : Rotation n) (A : Finset (Edge n)) (r : retainedDarts A) :
    retainedDarts (componentEdges σ A r.val) :=
  ⟨r.val, (mem_componentEdges σ A r.val r.val).mpr ⟨r.property, .rfl⟩⟩

def componentMap (M : PlanarMap n) (A : Finset (Edge n)) (r : retainedDarts A) :
    PlanarMap (submapSize (componentEdges M.val A r.val) (componentRoot M.val A r)) :=
  normalizedMap M _ (componentRoot M.val A r) (componentEdges_connected M.val A r.val)

theorem componentEdges_eq_of_reachable (σ : Rotation n) (A : Finset (Edge n))
    {r s : Dart n} (h : (clusterGraph σ A).Reachable r s) :
    componentEdges σ A r = componentEdges σ A s := by
  ext i
  simp only [componentEdges, Finset.mem_filter]
  exact and_congr_right (fun _ => ⟨fun hr => h.symm.trans hr, fun hs => h.trans hs⟩)

theorem componentEdges_disjoint (σ : Rotation n) (A : Finset (Edge n))
    {r s : Dart n} (h : ¬ (clusterGraph σ A).Reachable r s) :
    Disjoint (componentEdges σ A r) (componentEdges σ A s) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have hr := ((mem_componentEdges σ A r (i, false)).mp hi).2
  have hs := ((mem_componentEdges σ A s (i, false)).mp hj).2
  exact h (hr.trans hs.symm)

#print axioms componentMap
#print axioms componentEdges_disjoint
end CriticalFK.P73
