import CriticalFK.P73CutFaces
import CriticalFK.P73RootDichotomy

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv SimpleGraph

variable {n : ℕ+} {p : ℕ} {T : Decorated n}

theorem boundaryPerm_erase (σ : Rotation n) (A : Finset (Edge n)) (i : Edge n)
    (hi : i ∈ A) : boundaryPerm σ (A.erase i) =
      (@Equiv.swap (Dart n) (Classical.decEq _) (i, false) (i, true)) * boundaryPerm σ A := by
  have he := boundaryPerm_insert σ (A.erase i) i (Finset.notMem_erase i A)
  rw [Finset.insert_erase hi] at he
  rw [he, ← mul_assoc]
  exact (congrArg (fun q => q * boundaryPerm σ (A.erase i))
    (@Equiv.swap_mul_self (Dart n) (Classical.decEq _) (i, false) (i, true))).symm

theorem root_not_loopEdgeSet (h : IsDisk p T) (L : TriangleLoop T) :
    (root n).1 ∉ loopEdgeSet T L := by
  intro hr
  exact root_not_crossed h (inTriangleLoop_crossed T L
    ((mem_loopEdgeSet T L (root n)).mp hr))

theorem root_loop_distinct_cycles (h : IsDisk p T) (L : TriangleLoop T)
    (hL : faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T L) :
    ¬ (boundaryPerm T.1.val (loopEdgeSet T L)ᶜ).SameCycle
      (root n) (edgeFlip n (root n)) := by
  obtain ⟨c, hc, _⟩ := h.2.2.2.2
  intro hr
  have he : (loopCutPerm T L).SameCycle (root n) (edgeFlip n (root n)) := by
    rw [loopCutPerm_eq, Perm.sameCycle_inv]
    exact hr
  have he' := (loopCutPerm_sameCycle h hc L _ _).mp he
  simp only [loopCutLabel, dif_neg (boundary_not_loopFaceSet h L), dif_pos hL] at he'
  cases he'

def rootLoopRemoved (T : Decorated n) (L : TriangleLoop T) : Finset (Edge n) :=
  insert (root n).1 (loopEdgeSet T L)

theorem rootLoopRemoved_compl (T : Decorated n) (L : TriangleLoop T) :
    (rootLoopRemoved T L)ᶜ = (loopEdgeSet T L)ᶜ.erase (root n).1 := by
  ext i
  simp [rootLoopRemoved]

theorem root_loop_cut_count (h : IsDisk p T) (L : TriangleLoop T)
    (hL : faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T L) :
    cycleCount (boundaryPerm T.1.val (rootLoopRemoved T L)ᶜ) + 1 =
      cycleCount (loopCutPerm T L) := by
  rw [rootLoopRemoved_compl, boundaryPerm_erase _ _ _
    (Finset.mem_compl.mpr (root_not_loopEdgeSet h L)), loopCutPerm_eq, cycleCount_inv]
  exact cycleCount_swap_join _ _ _ (root_loop_distinct_cycles h L hL)

theorem root_loop_cut_components (h : IsDisk p T) (L : TriangleLoop T)
    (hL : faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T L) :
    k T.1.val (rootLoopRemoved T L)ᶜ = 2 := by
  have he := ribbonEuler T.1 (rootLoopRemoved T L)ᶜ
  have hb := ribbonEuler T.1 (loopEdgeSet T L)ᶜ
  rw [loop_separates_disk h L] at hb
  have hc := root_loop_cut_count h L hL
  rw [loopCutPerm_eq, cycleCount_inv] at hc
  have hd : ((rootLoopRemoved T L)ᶜ).card + 1 = ((loopEdgeSet T L)ᶜ).card := by
    rw [rootLoopRemoved_compl, Finset.card_erase_of_mem
      (Finset.mem_compl.mpr (root_not_loopEdgeSet h L))]
    have hp := Finset.card_pos.mpr
      ⟨(root n).1, Finset.mem_compl.mpr (root_not_loopEdgeSet h L)⟩
    omega
  omega

def rootLoopCutPerm (T : Decorated n) (L : TriangleLoop T) : Rotation n :=
  (boundaryPerm T.1.val (rootLoopRemoved T L)ᶜ)⁻¹

theorem rootLoopCutPerm_eq (h : IsDisk p T) (L : TriangleLoop T) :
    rootLoopCutPerm T L = loopCutPerm T L *
      (@Equiv.swap (Dart n) (Classical.decEq _) (root n) (edgeFlip n (root n))) := by
  rw [rootLoopCutPerm, rootLoopRemoved_compl, boundaryPerm_erase _ _ _
    (Finset.mem_compl.mpr (root_not_loopEdgeSet h L)), mul_inv_rev,
    @Equiv.swap_inv (Dart n) (Classical.decEq _) ((root n).1, false) ((root n).1, true),
    ← loopCutPerm_eq]
  rfl

theorem rootLoopCutPerm_count (h : IsDisk p T) (L : TriangleLoop T)
    (hL : faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T L) :
    cycleCount (rootLoopCutPerm T L) + (loopFaceSet T L).card + 1 =
      Fintype.card (Face T.1.val) + 2 := by
  have hc := root_loop_cut_count h L hL
  have hl := loopCutPerm_count h L
  rw [rootLoopCutPerm, cycleCount_inv]
  omega

#print axioms root_loop_cut_components
#print axioms rootLoopCutPerm_count
end CriticalFK.P73
