import CriticalFK.P38CellReadout
import CriticalFK.P38HeightReadout
import CriticalFK.P38Period

/-! Exact agreement below a common cell. The constant shift is applied to
both the physical height and the field. Integer multiples of the field
period are covered on one full-probability event. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open ST3

theorem heightCompatible_s43_readout {U : Window} {c d : ℝ} {k : Fld U}
    (hh : ∀ s, ActiveNode U c k s →
      HeightCompatible d (nodeState U c k s).1 (nodeState U c k s).2
        (restrictField (nodeState U c k s).1 k))
    {Γ : LoopCollection} (hΓ : S43.IsNestedReadout U c k Γ) :
    S43.IsNestedReadout U (c + d) (fieldHeightEquiv U d k) Γ := by
  obtain ⟨⟨e, he⟩, hsimple⟩ := s43_readout_iff.1 hΓ
  let q : ActiveIndex U (c + d) (fieldHeightEquiv U d k) ≃ ActiveIndex U c k :=
    Equiv.subtypeEquivRight fun s => and_congr_right fun _ => (heightCompatible_tree hh s).1
  apply s43_readout_iff.2
  refine ⟨⟨q.trans e, ?_⟩, hsimple⟩
  intro s
  change (occurrenceLoop (e (q s))).trace = _
  rw [he]
  have hstate := (heightCompatible_tree hh s.val).2 (q s).property.2
  rw [hstate]
  rfl

theorem heightCompatible_subtree {U : Window} {c d : ℝ} {k : Fld U}
    (hh : ∀ s, ActiveNode U c k s →
      HeightCompatible d (nodeState U c k s).1 (nodeState U c k s).2
        (restrictField (nodeState U c k s).1 k))
    (t : List ℕ) (ht : ActiveNode U c k t) :
    ∀ s, ActiveNode (nodeState U c k t).1 (nodeState U c k t).2
        (restrictField (nodeState U c k t).1 k) s →
      HeightCompatible d
        (nodeState (nodeState U c k t).1 (nodeState U c k t).2
          (restrictField (nodeState U c k t).1 k) s).1
        (nodeState (nodeState U c k t).1 (nodeState U c k t).2
          (restrictField (nodeState U c k t).1 k) s).2
        (restrictField
          (nodeState (nodeState U c k t).1 (nodeState U c k t).2
            (restrictField (nodeState U c k t).1 k) s).1
          (restrictField (nodeState U c k t).1 k)) := by
  intro s hs
  rw [P202.restrict_restrict (node_domain_subset_root U c k t)
    (node_domain_subset_root _ _ _ s), ← nodeState_append]
  exact hh (s ++ t) ((activeNode_append U c k s t).2 ⟨ht, hs⟩)

theorem localCollection_eq_of_common_cell
    {U V W : Window} {c b a d : ℝ} {k : Fld U} {l : Fld V}
    {Γ Δ : LoopCollection}
    (hΓ : ∀ t, ActiveNode U c k t →
      S43.IsNestedReadout (nodeState U c k t).1 (nodeState U c k t).2
        (restrictField (nodeState U c k t).1 k)
        (localCollection (onSphere (nodeState U c k t).1) Γ))
    (hΔ : ∀ t, ActiveNode V b l t →
      S43.IsNestedReadout (nodeState V b l t).1 (nodeState V b l t).2
        (restrictField (nodeState V b l t).1 l)
        (localCollection (onSphere (nodeState V b l t).1) Δ))
    (hh : ∀ s, ActiveNode U c k s →
      HeightCompatible d (nodeState U c k s).1 (nodeState U c k s).2
        (restrictField (nodeState U c k s).1 k))
    {s t : List ℕ} (hs : ActiveNode U c k s) (ht : ActiveNode V b l t)
    (hW : nodeState U c k s = (W, a))
    (hW' : nodeState V b l t = (W, a + d))
    (hfield : restrictField W l = fieldHeightEquiv W d (restrictField W k)) :
    localCollection (onSphere W) Γ = localCollection (onSphere W) Δ := by
  have h₁ := heightCompatible_s43_readout (heightCompatible_subtree hh s hs) (hΓ s hs)
  have h₂ := hΔ t ht
  rw [hW] at h₁
  rw [hW'] at h₂
  dsimp only at h₁ h₂
  rw [hfield] at h₂
  exact s43_readout_unique h₁ h₂

theorem localCollection_eq_on_smaller {A B : Set Sphere} (hAB : A ⊆ B)
    {Γ Δ : LoopCollection} (h : localCollection B Γ = localCollection B Δ) :
    localCollection A Γ = localCollection A Δ := by
  rw [← localCollection_mono hAB Γ, h, localCollection_mono hAB Δ]

theorem s43_ae_cell_readout_periods (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c),
      (∀ t, ActiveNode U c k t →
        S43.IsNestedReadout (nodeState U c k t).1 (nodeState U c k t).2
          (restrictField (nodeState U c k t).1 k)
          (localCollection (onSphere (nodeState U c k t).1)
            (nestingCollectionReader U c k))) ∧
      ∀ (n : ℤ) s, ActiveNode U c k s →
        HeightCompatible ((n : ℝ) * unsignedPeriod)
          (nodeState U c k s).1 (nodeState U c k s).2
          (restrictField (nodeState U c k s).1 k) := by
  exact (s43_ae_restrict_cell_readout h hU c).and
    (ae_all_iff.2 fun n : ℤ => s43_ae_node_heightCompatible h hU c ((n : ℝ) * unsignedPeriod))

#print axioms heightCompatible_s43_readout
#print axioms localCollection_eq_of_common_cell
#print axioms s43_ae_cell_readout_periods

end CriticalFK.P38
