import CriticalFK.P203GenerationRecovery
import CriticalFK.P203SignedValidity

/-! A canonical signed disk system determines the physical means of every
revealed generation. Only occupied cell labels are used. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P203
open S10 P38 P201

theorem signed_eq_node {U : Window} {c : ℝ} {h k : Fld U}
    (he : signedDiskSystem U c h = signedDiskSystem U c k)
    {s : List ℕ} (hn : s ≠ []) (ha : ActiveNode U c h s) :
    ActiveNode U c k s ∧ nodeWall U c h s = nodeWall U c k s := by
  have hh := congrFun he (Encodable.encode s)
  rw [signedDiskSystem_encode, signedDiskSystem_encode, signedNode,
    if_pos ⟨hn, ha⟩, signedNode] at hh
  split_ifs at hh with hk
  · exact ⟨hk.2, Option.some.inj hh⟩

theorem open_set_eq_component_frontier {D : Set ℂ} (ho : IsOpen D)
    (hc : IsPreconnected D) {z : ℂ} (hz : z ∈ D) :
    D = connectedComponentIn (frontier D)ᶜ z := by
  have hd : D ⊆ (frontier D)ᶜ := by
    intro x hx hf
    exact (disjoint_frontier_iff_isOpen.2 ho).le_bot ⟨hf, hx⟩
  apply Subset.antisymm (hc.subset_connectedComponentIn hz hd)
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset ho
    ⟨z, mem_connectedComponentIn (hd hz), hz⟩ ?_
  intro x hx
  by_contra hn
  exact (connectedComponentIn_subset _ _ hx.2) (by
    rw [frontier, ho.interior_eq]
    exact ⟨hx.1, hn⟩)

theorem node_domain_eq_of_signed_eq {U : Window}
    (hU : Bornology.IsBounded (points U)) {c : ℝ} {h k : Fld U}
    (he : signedDiskSystem U c h = signedDiskSystem U c k)
    (hh : ∀ s : ActiveIndex U c h, (nestingLoopReader U c h s).trace =
      frontier (onSphere (nodeState U c h s).1))
    (hk : ∀ s : ActiveIndex U c k, (nestingLoopReader U c k s).trace =
      frontier (onSphere (nodeState U c k s).1))
    {s : List ℕ} (ha : ActiveNode U c h s) :
    (nodeState U c h s).1 = (nodeState U c k s).1 := by
  cases s with
  | nil => rfl
  | cons i s =>
    have hn : i :: s ≠ [] := List.cons_ne_nil _ _
    obtain ⟨hb, hw⟩ := signed_eq_node he hn ha
    have ht := congrArg (fun W : S10.Wall => W.loop.trace) hw
    rw [nodeWall_loop _ _ _ _ hn, nodeWall_loop _ _ _ _ hn,
      hh ⟨i :: s, hn, ha⟩, hk ⟨i :: s, hn, hb⟩,
      frontier_onSphere_of_bounded (node_domain_bounded hU c h (i :: s)),
      frontier_onSphere_of_bounded (node_domain_bounded hU c k (i :: s))] at ht
    have hf : frontier (points (nodeState U c h (i :: s)).1) =
        frontier (points (nodeState U c k (i :: s)).1) :=
      (Set.image_injective.mpr OnePoint.coe_injective) ht
    have ch : IsPreconnected (points (nodeState U c h (i :: s)).1) := by
      change IsPreconnected (points (cell (nodeState U c h s).1 (nodeLayer U c h s) i))
      rw [P202.points_cell ha.2]
      exact isPreconnected_connectedComponentIn
    have ck : IsPreconnected (points (nodeState U c k (i :: s)).1) := by
      change IsPreconnected (points (cell (nodeState U c k s).1 (nodeLayer U c k s) i))
      rw [P202.points_cell hb.2]
      exact isPreconnected_connectedComponentIn
    apply TopologicalSpace.Opens.ext
    exact (open_set_eq_component_frontier (nodeState U c h (i :: s)).1.isOpen ch
      (rationalPoint_mem_cell ha.2)).trans
      ((congrArg (fun F : Set ℂ => connectedComponentIn Fᶜ (rationalPoint i)) hf).trans
        (open_set_eq_component_frontier (nodeState U c k (i :: s)).1.isOpen ck
          (rationalPoint_mem_cell hb.2)).symm)

theorem node_height_eq_of_signed_eq {U : Window} {c : ℝ} {h k : Fld U}
    (he : signedDiskSystem U c h = signedDiskSystem U c k)
    (hh : ∀ s, ActiveNode U c h s → RootLabelSteps (nodeState U c h s).1
      (nodeState U c h s).2 (restrictField (nodeState U c h s).1 h))
    (hk : ∀ s, ActiveNode U c k s → RootLabelSteps (nodeState U c k s).1
      (nodeState U c k s).2 (restrictField (nodeState U c k s).1 k))
    {s : List ℕ} (ha : ActiveNode U c h s) :
    (nodeState U c h s).2 = (nodeState U c k s).2 := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    obtain ⟨hb, hw⟩ := signed_eq_node he (List.cons_ne_nil _ _) ha
    have hp := ih ha.1
    have h1 := hh s ha.1 i ha.2
    have h2 := hk s hb.1 i hb.2
    change (nodeState U c h (i :: s)).2 = (nodeState U c h s).2 - 2 * heightGap ∨
      (nodeState U c h (i :: s)).2 = (nodeState U c h s).2 + 2 * heightGap at h1
    change (nodeState U c k (i :: s)).2 = (nodeState U c k s).2 - 2 * heightGap ∨
      (nodeState U c k (i :: s)).2 = (nodeState U c k s).2 + 2 * heightGap at h2
    have hw' := congrArg S10.Wall.leftPoint hw
    change (if (nodeState U c h s).2 < (nodeState U c h (i :: s)).2 then pole
        else pt (rationalPoint i)) =
      (if (nodeState U c k s).2 < (nodeState U c k (i :: s)).2 then pole
        else pt (rationalPoint i)) at hw'
    have hg := heightGap_pos
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rw [h1, h2, hp]
    · rw [if_neg (by linarith), if_pos (by linarith)] at hw'
      exact (OnePoint.coe_ne_infty _ hw').elim
    · rw [if_pos (by linarith), if_neg (by linarith)] at hw'
      exact (OnePoint.coe_ne_infty _ hw'.symm).elim
    · rw [h1, h2, hp]

theorem generation_mean_eq_of_nodes {U : Window} {c : ℝ} {h k : Fld U}
    {n : ℕ} {A B : Layer} (hA : GenerationCells U c h n A)
    (hB : GenerationCells U c k n B)
    (ha : ∀ s, ActiveNode U c h s ↔ ActiveNode U c k s)
    (he : ∀ s, ActiveNode U c h s → nodeState U c h s = nodeState U c k s) :
    layerMean U A = layerMean U B := by
  have transfer (i : ℕ) (hi : idx (off U A) i) :
      ∃ j, idx (off U B) j ∧ cel (off U A) i = cel (off U B) j ∧ A.label i = B.label j := by
    obtain ⟨s, hs, has, hes⟩ := hA.2 i hi
    obtain ⟨j, hj, hej⟩ := hB.1 s hs ((ha s).1 has)
    have hpair := hes.symm.trans ((he s has).trans hej)
    exact ⟨j, hj, congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
  have off_eq : off U A = off U B := by
    apply le_antisymm
    · intro z hz
      obtain ⟨j, hj, hc, _⟩ := transfer _ (ix_spec hz).1
      have hz' := mem_cel_ix hz
      rw [hc] at hz'
      exact cel_le _ _ hz'
    · intro z hz
      obtain ⟨s, hs, has, hes⟩ := hB.2 _ (ix_spec hz).1
      have has' := (ha s).2 has
      obtain ⟨i, hi, hei⟩ := hA.1 s hs has'
      have hc := congrArg Prod.fst (hes.symm.trans ((he s has').symm.trans hei))
      dsimp only at hc
      have hz' := mem_cel_ix hz
      rw [hc] at hz'
      exact cel_le _ _ hz'
  funext z
  by_cases hz : z ∈ off U A
  · obtain ⟨j, hj, hc, hl⟩ := transfer _ (ix_spec hz).1
    have hz' := mem_cel_ix hz
    rw [hc] at hz'
    rw [layerMean_eq, if_pos hz, layerMean_eq, if_pos (off_eq ▸ hz),
      (mem_cel.1 hz').2.1, hl]
  · rw [layerMean_eq, if_neg hz, layerMean_eq, if_neg (off_eq ▸ hz)]

end CriticalFK.P203
