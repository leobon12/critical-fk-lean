import CriticalFK.F06ArcBridges

/-! # Excluding edges from a recovered face -/

namespace CriticalFK.F06

open Set Topology MoT.Top.Moore MoT.Pf.S01_M4
open scoped unitInterval

theorem arc_endpoints_ne {X : Type*} [TopologicalSpace X] {A : Set X} {a b : X}
    (hA : IsArc A a b) : a ≠ b := by
  obtain ⟨γ, -, hi, h0, h1, -⟩ := hA
  intro hab
  exact (zero_ne_one : (0 : I) ≠ 1) (hi (h0.trans (hab.trans h1.symm)))

theorem arc_sdiff_source_preconnected {X : Type*} [TopologicalSpace X]
    {A : Set X} {a b : X} (hA : IsArc A a b) : IsPreconnected (A \ {a}) := by
  obtain ⟨γ, hc, hi, h0, -, hR⟩ := hA
  have he : A \ {a} = γ '' Ioi (0 : I) := by
    apply Subset.antisymm
    · rintro x ⟨hx, hxa⟩
      obtain ⟨t, rfl⟩ := hR.symm ▸ hx
      refine ⟨t, lt_of_le_of_ne unitInterval.nonneg' ?_, rfl⟩
      intro ht
      exact hxa (ht ▸ h0)
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨hR ▸ mem_range_self t, ?_⟩
      intro hta
      exact ht.ne' (hi ((mem_singleton_iff.1 hta).trans h0.symm))
  rw [he]
  exact isPreconnected_Ioi.image γ hc.continuousOn

theorem arc_sdiff_ends_preconnected {X : Type*} [TopologicalSpace X]
    {A : Set X} {a b : X} (hA : IsArc A a b) : IsPreconnected (A \ {a, b}) := by
  obtain ⟨γ, hc, hi, h0, h1, hR⟩ := hA
  have he : A \ {a, b} = γ '' Ioo (0 : I) 1 := by
    apply Subset.antisymm
    · rintro x ⟨hx, hxe⟩
      obtain ⟨t, rfl⟩ := hR.symm ▸ hx
      refine ⟨t, ⟨lt_of_le_of_ne unitInterval.nonneg' ?_,
        lt_of_le_of_ne unitInterval.le_one' ?_⟩, rfl⟩
      · intro ht
        exact hxe (Or.inl (ht ▸ h0))
      · intro ht
        exact hxe (Or.inr (ht ▸ h1))
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨hR ▸ mem_range_self t, ?_⟩
      rintro (ha | hb)
      · exact ht.1.ne' (hi (ha.trans h0.symm))
      · exact ht.2.ne (hi (hb.trans h1.symm))
  rw [he]
  exact isPreconnected_Ioo.image γ hc.continuousOn

/-- An edge with both ends outside a face, and with at most its terminal end on the
frontier, stays outside the face. -/
theorem arc_avoids_face {X : Type*} [TopologicalSpace X]
    {A W : Set X} {a b : X} (hA : IsArc A a b) (hW : IsOpen W)
    (ha : a ∉ W) (hb : b ∉ W) (hfront : A ∩ frontier W ⊆ {b}) : Disjoint A W := by
  have hc := arc_sdiff_source_preconnected (isArc_symm hA)
  have hdis : Disjoint (A \ {b}) (frontier W) := by
    exact disjoint_left.2 fun x hx hxbd => hx.2 (hfront ⟨hx.1, hxbd⟩)
  apply disjoint_left.2
  intro x hx hxW
  have hxb : x ∉ ({b} : Set X) := fun he => hb ((mem_singleton_iff.1 he) ▸ hxW)
  have hsub := subset_of_disjoint_frontier hW hc hdis ⟨x, ⟨hx, hxb⟩, hxW⟩
  exact ha (hsub ⟨(ends_mem_of_isArc hA).1, arc_endpoints_ne hA⟩)

end CriticalFK.F06
