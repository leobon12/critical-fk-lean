import CriticalFK.P73RootCutConnectivity

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv

variable {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) (a b : Dart n)
  (hs : ¬ (clusterGraph σ A).Reachable a b)
  (hc : ∀ x, (clusterGraph σ A).Reachable a x ∨ (clusterGraph σ A).Reachable b x)

def retainedComponents :
    retainedDarts (componentEdges σ A a) ⊕ retainedDarts (componentEdges σ A b) ≃ retainedDarts A :=
  Equiv.ofBijective (Sum.elim (componentDartInclusion σ A a) (componentDartInclusion σ A b)) ⟨by
    rintro (x | x) (y | y) he
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : retainedDarts A => z.val) he))
    · have hxy : x.val = y.val := congrArg Subtype.val he
      have hx := ((mem_componentEdges σ A a x.val).mp x.property).2
      have hy := ((mem_componentEdges σ A b y.val).mp y.property).2
      exact (hs (hx.trans (hxy ▸ hy).symm)).elim
    · have hxy : x.val = y.val := congrArg Subtype.val he
      have hx := ((mem_componentEdges σ A b x.val).mp x.property).2
      have hy := ((mem_componentEdges σ A a y.val).mp y.property).2
      exact (hs (hy.trans (hxy ▸ hx).symm)).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun z : retainedDarts A => z.val) he)), by
    intro x
    rcases hc x.val with hx | hx
    · exact ⟨.inl ⟨x.val, (mem_componentEdges σ A a x.val).mpr ⟨x.property,hx⟩⟩, rfl⟩
    · exact ⟨.inr ⟨x.val, (mem_componentEdges σ A b x.val).mpr ⟨x.property,hx⟩⟩, rfl⟩⟩

theorem retainedComponents_flip : Function.Semiconj (retainedComponents σ A a b hs hc)
    (sumCongr (submapFlip (componentEdges σ A a)) (submapFlip (componentEdges σ A b))) (submapFlip A) := by
  rintro (x | y) <;> rfl

theorem retainedComponents_boundary : Function.Semiconj (retainedComponents σ A a b hs hc)
    (sumCongr (submapBoundary σ (componentEdges σ A a)) (submapBoundary σ (componentEdges σ A b)))
    (submapBoundary σ A) := by
  rintro (x | y)
  · exact component_boundary_semiconj σ A a x
  · exact component_boundary_semiconj σ A b y

#print axioms retainedComponents
end CriticalFK.P73
