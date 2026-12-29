import CriticalFK.P38ConformalLocal
import CriticalFK.P38TreeReindex

/-! Transport of the actual iteration, including the induced permutation
of its countable cell names. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped Classical

namespace CriticalFK.P38
open S10

theorem conformalPullWindow_self {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) : conformalPullWindow hf V = U := by
  apply TopologicalSpace.Opens.ext
  exact inter_eq_left.2 hf.2.mapsTo

theorem conformalPullWindow_eq_of_image {U V D E : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (hDU : D ≤ U)
    (him : f '' points D = points E) : D = conformalPullWindow hf E := by
  apply TopologicalSpace.Opens.ext
  ext z
  constructor
  · intro hz
    exact ⟨hDU hz, him ▸ mem_image_of_mem f hz⟩
  · rintro ⟨hz, hfz⟩
    obtain ⟨w, hw, he⟩ := him.symm ▸ hfz
    exact hf.2.injOn (hDU hw) hz he ▸ hw

theorem conformalIndex_bijOn {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (A : Layer) :
    BijOn (fun n => P201.ix (P201.off V A) (f (rationalPoint n)))
      {n | CellIndex U (conformalPullLayer U V f A) n} {n | CellIndex V A n} := by
  refine ⟨fun n hn => (conformalCellIndex hf A ⟨n, hn⟩).property, ?_, ?_⟩
  · intro n hn m hm he
    exact congrArg Subtype.val (conformalCellIndex_injective hf A
      (a₁ := ⟨n, hn⟩) (a₂ := ⟨m, hm⟩) (Subtype.ext he))
  · intro m hm
    obtain ⟨n, hn⟩ := conformalCellIndex_surjective hf A ⟨m, hm⟩
    exact ⟨n.val, n.property, congrArg Subtype.val hn⟩

def conformalTreeIndex (V : Window) (c : ℝ) (k : Fld V) (f : ℂ → ℂ)
    (s : List ℕ) (i : ℕ) : ℕ :=
  P201.ix (P201.off (nodeState V c k s).1 (nodeLayer V c k s)) (f (rationalPoint i))

theorem conformal_nodeLayer {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) {c : ℝ} {k : Fld V} {s t : List ℕ}
    (he : nodeState U c (distPullback hf k) s =
      (conformalPullWindow hf (nodeState V c k t).1, (nodeState V c k t).2))
    (hk : ConformalCompatible hf (nodeState V c k t).1 (nodeState V c k t).2
      (restrictField (nodeState V c k t).1 k)) :
    (nodeLayer U c (distPullback hf k) s).trace =
      (conformalPullLayer (conformalPullWindow hf (nodeState V c k t).1)
        (nodeState V c k t).1 f (nodeLayer V c k t)).trace ∧
    ∀ i, CellIndex (conformalPullWindow hf (nodeState V c k t).1)
      (conformalPullLayer (conformalPullWindow hf (nodeState V c k t).1)
        (nodeState V c k t).1 f (nodeLayer V c k t)) i →
      (nodeLayer U c (distPullback hf k) s).label i =
        (conformalPullLayer (conformalPullWindow hf (nodeState V c k t).1)
          (nodeState V c k t).1 f (nodeLayer V c k t)).label i := by
  have hW := node_domain_subset_root V c k t
  have hL : nodeLayer U c (distPullback hf k) s =
      rootLayer (conformalPullWindow hf (nodeState V c k t).1) (nodeState V c k t).2
        (distPullback (conformalPullWindow_bijection hf hW)
          (restrictField (nodeState V c k t).1 k)) := by
    unfold nodeLayer
    rw [he]
    dsimp only
    rw [restrict_distPullback hf _ (conformalPullWindow_le hf _) hW]
  rw [hL]
  exact hk hW

theorem conformal_tree_states {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) {c : ℝ} {k : Fld V}
    (hk : ∀ t, ActiveNode V c k t →
      ConformalCompatible hf (nodeState V c k t).1 (nodeState V c k t).2
        (restrictField (nodeState V c k t).1 k))
    (s : List ℕ) (hs : ActiveNode U c (distPullback hf k) s) :
    let t := treeReindex (conformalTreeIndex V c k f) s
    ActiveNode V c k t ∧ nodeState U c (distPullback hf k) s =
      (conformalPullWindow hf (nodeState V c k t).1, (nodeState V c k t).2) := by
  induction s with
  | nil =>
    exact ⟨trivial, by simp only [treeReindex, nodeState, conformalPullWindow_self hf]⟩
  | cons i s ih =>
    obtain ⟨ht, he⟩ := ih hs.1
    let t := treeReindex (conformalTreeIndex V c k f) s
    let W := (nodeState V c k t).1
    let A := nodeLayer V c k t
    let D := conformalPullWindow hf W
    let B := conformalPullLayer D W f A
    let m := conformalTreeIndex V c k f t i
    have hW := node_domain_subset_root V c k t
    have hc := conformalPullWindow_bijection hf hW
    have hL := conformal_nodeLayer hf he (hk t ht)
    have hi : CellIndex D B i := by
      have hi := hs.2
      rw [he] at hi
      exact (cellIndex_of_trace_eq D hL.1 i).1 hi
    have hm : CellIndex W A m := (conformalIndex_bijOn hc A).mapsTo hi
    have him : f '' points (cell D B i) = points (cell W A m) :=
      conformalPullLayer_image_cell hc A hi
    have heD : cell D B i = conformalPullWindow hf (cell W A m) :=
      conformalPullWindow_eq_of_image hf
        ((P202.cell_le' _ _ _).trans (conformalPullWindow_le hf W)) him
    refine ⟨⟨ht, hm⟩, ?_⟩
    change (cell _ (nodeLayer U c (distPullback hf k) s) i,
      (nodeLayer U c (distPullback hf k) s).label i) =
      (conformalPullWindow hf (cell W A m), A.label m)
    rw [he]
    exact Prod.ext ((cell_of_trace_eq D hL.1 i).trans heD) (hL.2 i hi)

#print axioms conformal_tree_states

end CriticalFK.P38
