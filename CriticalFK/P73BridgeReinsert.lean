import CriticalFK.P73BridgeCorner
import CriticalFK.P73PointInsertion

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv SimpleGraph

variable {n : ℕ+} (σ : Rotation n) (a : Dart n)
  (ha : a.1 = (root n).1)
  (hs : ¬ (clusterGraph σ (bridgeRetained n)).Reachable a (edgeFlip n a))

include ha hs in
theorem bridge_component_membership (x : Dart n) :
    x.1 ∈ componentEdges σ (bridgeRetained n) a ↔
      x ≠ a ∧ (clusterGraph σ (bridgeRetained n)).Reachable a x := by
  rw [mem_componentEdges]
  constructor
  · rintro ⟨hm, hr⟩
    refine ⟨?_, hr⟩
    intro he
    subst x
    simpa [ha] using hm
  · rintro ⟨hn, hr⟩
    refine ⟨?_, hr⟩
    simp only [Finset.mem_compl, Finset.mem_singleton]
    intro he
    rcases edge_dart_cases a x (he.trans ha.symm) with he | he
    · exact hn he
    · exact hs (he ▸ hr)

def bridgeComponentExtend : retainedDarts (componentEdges σ (bridgeRetained n) a) ⊕ Unit → Dart n :=
  Sum.elim Subtype.val (fun _ => a)

def bridgeCappedEquiv :
    retainedDarts (componentEdges σ (bridgeRetained n) a) ⊕ Unit ≃
      {x : Dart n // (clusterGraph σ (bridgeRetained n)).Reachable a x} :=
  Equiv.ofBijective (fun z => ⟨bridgeComponentExtend σ a z, by
    rcases z with x | u
    · exact ((mem_componentEdges σ (bridgeRetained n) a x.val).mp x.property).2
    · exact .rfl⟩) ⟨by
      rintro (x | u) (y | v) h
      · apply congrArg Sum.inl
        apply Subtype.ext
        exact congrArg (fun z : {x : Dart n // (clusterGraph σ (bridgeRetained n)).Reachable a x} => z.val) h
      · exact (((bridge_component_membership σ a ha hs x.val).mp x.property).1
          (congrArg Subtype.val h)).elim
      · exact (((bridge_component_membership σ a ha hs y.val).mp y.property).1
          (congrArg Subtype.val h).symm).elim
      · exact congrArg Sum.inr (Subsingleton.elim _ _), by
      rintro ⟨x, hx⟩
      by_cases he : x = a
      · exact ⟨.inr (), Subtype.ext he.symm⟩
      · exact ⟨.inl ⟨x, (bridge_component_membership σ a ha hs x).mpr ⟨he, hx⟩⟩, rfl⟩⟩

include ha hs in
theorem bridge_reinsert_rotation
    (r : retainedDarts (componentEdges σ (bridgeRetained n) a)) (hr : r.val = σ.symm a) :
    Function.Semiconj (bridgeComponentExtend σ a)
      (pointInsert (submapRotation σ (componentEdges σ (bridgeRetained n) a)) r) σ := by
  let B := componentEdges σ (bridgeRetained n) a
  have hna : a.1 ∉ B := by
    intro hm
    exact ((bridge_component_membership σ a ha hs a).mp hm).1 rfl
  have hra : σ r.val = a := by rw [hr, apply_symm_apply]
  have hfa : σ a ≠ a := by
    intro hh
    have he : a = r.val := σ.injective (hh.trans hra.symm)
    exact hna (he ▸ r.property)
  have hfaB : (σ a).1 ∈ B :=
    (bridge_component_membership σ a ha hs (σ a)).mpr
      ⟨hfa, cluster_rotate σ (bridgeRetained n) a⟩
  have hreturn : (submapRotation σ B r).val = σ a := by
    have ht : σ^[2] r.val = σ a := by change σ (σ r.val) = σ a; rw [hra]
    have hh := returnPerm_apply_of σ {x | x.1 ∈ B} r (k := 2) (by omega)
      (ht ▸ hfaB) (by
        intro i hi hi'
        have he : i = 1 := by omega
        rw [he]
        change (σ r.val).1 ∉ B
        rw [hra]
        exact hna)
    exact hh.trans ht
  rintro (x | u)
  · by_cases hx : x = r
    · subst x
      rw [pointInsert_at]
      exact hra.symm
    · rw [pointInsert_other _ _ _ hx]
      change (submapRotation σ B x).val = σ x.val
      apply returnPerm_apply_one
      apply (bridge_component_membership σ a ha hs (σ x.val)).mpr
      constructor
      · intro he
        exact hx (Subtype.ext (σ.injective (he.trans hra.symm)))
      · exact ((bridge_component_membership σ a ha hs x.val).mp x.property).2.trans
          (cluster_rotate σ (bridgeRetained n) x.val)
  · cases u
    rw [pointInsert_new]
    exact hreturn

#print axioms bridgeCappedEquiv
#print axioms bridge_reinsert_rotation
end CriticalFK.P73
