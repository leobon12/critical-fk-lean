import CriticalFK.P221Stages
import CriticalFK.P214Sweep

/-! Recover actual layers from the complete common hierarchy. The geometric
premises are explicit; equality of node data alone does not control a junk
layer outside its domain. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem layer_trace_eq_complement_cells (U : Window) (A : Layer)
    (hr : frontier (points U) ⊆ A.trace)
    (hc : A.trace ⊆ closure (points U)) :
    A.trace = closure (points U) \ ⋃ i, points (cell U A i) := by
  ext z
  constructor
  · intro hz
    refine ⟨hc hz, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro i hi
    exact (P214.cell_subset U A i hi).2 hz
  · rintro ⟨hz, hn⟩
    by_cases hzU : z ∈ points U
    · by_contra hzA
      obtain ⟨i, hi⟩ := P202.exists_cell ⟨hzU, hzA⟩
      exact hn (mem_iUnion.mpr ⟨i, hi⟩)
    · exact hr ⟨hz, fun hi => hzU (interior_subset hi)⟩

theorem layer_eq_of_cells_labels (U V : Window) (A B : Layer)
    (hUV : U = V)
    (hrA : frontier (points U) ⊆ A.trace)
    (hcA : A.trace ⊆ closure (points U))
    (hrB : frontier (points V) ⊆ B.trace)
    (hcB : B.trace ⊆ closure (points V))
    (hd : ∀ i, cell U A i = cell V B i)
    (hm : ∀ i, A.label i = B.label i) : A = B := by
  have ht : A.trace = B.trace := by
    rw [layer_trace_eq_complement_cells U A hrA hcA,
      layer_trace_eq_complement_cells V B hrB hcB]
    rw [hUV] at hd ⊢
    congr 1
    exact iUnion_congr fun i => congrArg points (hd i)
  have hl : A.label = B.label := funext hm
  cases A with
  | mk A f =>
    cases B with
    | mk B g =>
      have he : A = B := SetLike.coe_injective ht
      cases he
      cases hl
      rfl

theorem halfLayer_eq_of_children (N M : HalfNode) (c d : ℝ)
    (hd : N.domain = M.domain)
    (hrN : frontier (points N.domain) ⊆ (halfLayer N.domain N.mean N.field).trace)
    (hcN : (halfLayer N.domain N.mean N.field).trace ⊆ closure (points N.domain))
    (hrM : frontier (points M.domain) ⊆ (halfLayer M.domain M.mean M.field).trace)
    (hcM : (halfLayer M.domain M.mean M.field).trace ⊆ closure (points M.domain))
    (hn : ∀ i, (nextHalf c N i).domain = (nextHalf d M i).domain ∧
      (nextHalf c N i).mean = (nextHalf d M i).mean) :
    halfLayer N.domain N.mean N.field = halfLayer M.domain M.mean M.field := by
  apply layer_eq_of_cells_labels _ _ _ _ hd hrN hcN hrM hcM
  · exact fun i => (hn i).1
  · intro i
    exact (div_left_inj' heightGap_pos.ne').mp (hn i).2

/-- The complete raw hierarchy records the means even beyond old stopping
flags. Thus it recovers the first two restarted layers as well. -/
theorem sameInternal_halfLayer (C D : UnroutedCaller)
    (he : SameInternalHierarchy C D) (a : List ℕ)
    (hC : let N := sweepNode C.node.domain C.node.mean C.node.field a
      frontier (points N.domain) ⊆ (halfLayer N.domain N.mean N.field).trace ∧
      (halfLayer N.domain N.mean N.field).trace ⊆ closure (points N.domain))
    (hD : let N := sweepNode D.node.domain D.node.mean D.node.field a
      frontier (points N.domain) ⊆ (halfLayer N.domain N.mean N.field).trace ∧
      (halfLayer N.domain N.mean N.field).trace ⊆ closure (points N.domain)) :
    let N := sweepNode C.node.domain C.node.mean C.node.field a
    let M := sweepNode D.node.domain D.node.mean D.node.field a
    halfLayer N.domain N.mean N.field = halfLayer M.domain M.mean M.field := by
  apply halfLayer_eq_of_children _ _ C.node.mean D.node.mean
    (he.2.2 a).1 hC.1 hC.2 hD.1 hD.2
  intro i
  simpa only [P214.sweepNode_append_singleton] using
    And.intro (he.2.2 (a ++ [i])).1 (he.2.2 (a ++ [i])).2.1

theorem sameInternal_drawn (C D : UnroutedCaller)
    (he : SameInternalHierarchy C D)
    (hC : ∀ a, let N := sweepNode C.node.domain C.node.mean C.node.field a
      N.present = true → N.active = true →
      frontier (points N.domain) ⊆ (halfLayer N.domain N.mean N.field).trace ∧
      (halfLayer N.domain N.mean N.field).trace ⊆ closure (points N.domain))
    (hD : ∀ a, let N := sweepNode D.node.domain D.node.mean D.node.field a
      N.present = true → N.active = true →
      frontier (points N.domain) ⊆ (halfLayer N.domain N.mean N.field).trace ∧
      (halfLayer N.domain N.mean N.field).trace ⊆ closure (points N.domain))
    (n : ℕ) :
    drawnHalfLayers C.node.domain C.node.mean C.node.field n =
      drawnHalfLayers D.node.domain D.node.mean D.node.field n := by
  unfold drawnHalfLayers
  apply congrArg closure
  congr 1
  · rw [he.1]
  · apply iUnion_congr
    intro a
    apply iUnion_congr
    intro ha
    have hp := (he.2.2 a).2.2.1
    have hact := (he.2.2 a).2.2.2
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨h, hz⟩
      have h' := And.intro (hp ▸ h.1) (hact ▸ h.2)
      exact ⟨h', sameInternal_halfLayer C D he a (hC a h.1 h.2)
        (hD a h'.1 h'.2) ▸ hz⟩
    · rintro ⟨h, hz⟩
      have h' := And.intro (hp.symm ▸ h.1) (hact.symm ▸ h.2)
      exact ⟨h', (sameInternal_halfLayer C D he a (hC a h'.1 h'.2)
        (hD a h.1 h.2)).symm ▸ hz⟩

theorem cellIndexAt_eq_of_cells (U V : Window) (A B : Layer)
    (hd : ∀ i, cell U A i = cell V B i) (z : ℂ) :
    cellIndexAt U A z = cellIndexAt V B z := by
  unfold cellIndexAt
  simp only [hd]

theorem layerMean_eq_of_cells_labels (U V : Window) (A B : Layer)
    (hd : ∀ i, cell U A i = cell V B i)
    (hl : ∀ i, A.label i = B.label i) (z : ℂ) :
    layerMean U A z = layerMean V B z := by
  unfold layerMean
  rw [cellIndexAt_eq_of_cells U V A B hd z]
  simp only [hd, hl]

theorem sameInternal_layerMean (C D : UnroutedCaller)
    (he : SameInternalHierarchy C D) (a : List ℕ) (z : ℂ) :
    let N := sweepNode C.node.domain C.node.mean C.node.field a
    let M := sweepNode D.node.domain D.node.mean D.node.field a
    layerMean N.domain (halfLayer N.domain N.mean N.field) z =
      layerMean M.domain (halfLayer M.domain M.mean M.field) z := by
  apply layerMean_eq_of_cells_labels
  · intro i
    simpa only [P214.sweepNode_append_singleton, nextHalf] using
      (he.2.2 (a ++ [i])).1
  · intro i
    apply (div_left_inj' heightGap_pos.ne').mp
    simpa only [P214.sweepNode_append_singleton, nextHalf] using
      (he.2.2 (a ++ [i])).2.1

/-- Even the invalid-point convention is determined by the raw node data.
No layer regularity is needed for this scalar readout. -/
theorem sameInternal_stageMean (C D : UnroutedCaller)
    (he : SameInternalHierarchy C D) (k : Fin 2) (z : ℂ) :
    stageMean C k z = stageMean D k z := by
  have hi : cellIndexAt C.node.domain
      (halfLayer C.node.domain C.node.mean C.node.field) z =
      cellIndexAt D.node.domain
        (halfLayer D.node.domain D.node.mean D.node.field) z := by
    apply cellIndexAt_eq_of_cells
    intro i
    exact (he.2.2 [i]).1
  unfold stageMean
  dsimp only
  split_ifs with hk
  · exact congrArg₂ (fun x y : ℝ => x - y * heightGap)
      (sameInternal_layerMean C D he [] z) he.2.1
  · rw [← hi]
    exact congrArg₂ (fun x y : ℝ => x - y * heightGap)
      (sameInternal_layerMean C D he
        [cellIndexAt C.node.domain (halfLayer C.node.domain C.node.mean C.node.field) z] z)
      he.2.1

theorem sameInternal_local_readouts (C D : UnroutedCaller)
    (he : SameInternalHierarchy C D)
    (hC : ∀ a, let N := sweepNode C.node.domain C.node.mean C.node.field a
      N.present = true → N.active = true →
      frontier (points N.domain) ⊆ (halfLayer N.domain N.mean N.field).trace ∧
      (halfLayer N.domain N.mean N.field).trace ⊆ closure (points N.domain))
    (hD : ∀ a, let N := sweepNode D.node.domain D.node.mean D.node.field a
      N.present = true → N.active = true →
      frontier (points N.domain) ⊆ (halfLayer N.domain N.mean N.field).trace ∧
      (halfLayer N.domain N.mean N.field).trace ⊆ closure (points N.domain))
    (U : Window) :
    localLayer C U = localLayer D U ∧ componentGrouping C U = componentGrouping D U := by
  have ht (k : Fin 2) : stageTrace C k = stageTrace D k :=
    sameInternal_drawn C D he hC hD (k.val + 1)
  constructor
  · funext k
    unfold localLayer
    simp only [ht, he.1, sameInternal_stageMean C D he]
  · funext k i j
    unfold componentGrouping
    rw [ht, he.1]

end CriticalFK.P221
