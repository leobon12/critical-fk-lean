import CriticalFK.P221Stages
import CriticalFK.P221LabelPatterns

/-! Component constancy and the finite scalar alphabet of the actual S11
stage means. The adjacent-height assertions are explicit geometric premises;
invalid point values are removed by the local-layer guard. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem cellIndexAt_of_mem {U : Window} {A : Layer} {i : ℕ} {z : ℂ}
    (hz : z ∈ points (cell U A i)) : cellIndexAt U A z = i := by
  have he : ∃ n, z ∈ points (cell U A n) := ⟨i, hz⟩
  unfold cellIndexAt
  rw [dite_eq_left he]
  exact P202.cell_unique (Nat.find_spec he) hz

theorem cell_eq_component_at {U : Window} {A : Layer} {i : ℕ} {z : ℂ}
    (hz : z ∈ points (cell U A i)) :
    points (cell U A i) = connectedComponentIn (points U \ A.trace) z := by
  have hi := P202.index_of_mem hz
  rw [P202.cell_of_index hi] at hz ⊢
  change z ∈ connectedComponentIn (points (P202.offL U A)) (rationalPoint i) at hz
  change connectedComponentIn (points (P202.offL U A)) (rationalPoint i) = _
  rw [P202.points_offL] at hz ⊢
  exact connectedComponentIn_eq hz

theorem layer_readers_constant_on_component (U : Window) (A : Layer)
    {x y : ℂ} (hx : x ∈ points U \ A.trace)
    (hy : y ∈ connectedComponentIn (points U \ A.trace) x) :
    cellIndexAt U A x = cellIndexAt U A y ∧ layerMean U A x = layerMean U A y := by
  obtain ⟨i, hxi⟩ := P202.exists_cell hx
  have hyi : y ∈ points (cell U A i) := (cell_eq_component_at hxi).symm ▸ hy
  exact ⟨(cellIndexAt_of_mem hxi).trans (cellIndexAt_of_mem hyi).symm,
    (P202.layerMean_of_mem hxi).trans (P202.layerMean_of_mem hyi).symm⟩

theorem firstLayer_subset_stageTrace (C : UnroutedCaller) (k : Fin 2) :
    (halfLayer C.node.domain C.node.mean C.node.field).trace ⊆ stageTrace C k := by
  intro z hz
  apply subset_closure
  exact Or.inr (mem_iUnion.mpr ⟨[], mem_iUnion.mpr
    ⟨by simp, mem_iUnion.mpr ⟨⟨rfl, rfl⟩, hz⟩⟩⟩)

theorem secondLayer_subset_stageTrace (C : UnroutedCaller)
    (hl : ∀ i, CellIndex C.node.domain (halfLayer C.node.domain C.node.mean C.node.field) i →
      (halfLayer C.node.domain C.node.mean C.node.field).label i =
        (C.node.mean - 1) * heightGap ∨
      (halfLayer C.node.domain C.node.mean C.node.field).label i =
        (C.node.mean + 1) * heightGap)
    (i : ℕ) (hi : CellIndex C.node.domain
      (halfLayer C.node.domain C.node.mean C.node.field) i) :
    let A := halfLayer C.node.domain C.node.mean C.node.field
    (halfLayer (cell C.node.domain A i) (A.label i / heightGap)
      (restrictField (cell C.node.domain A i) C.node.field)).trace ⊆ stageTrace C 1 := by
  dsimp only
  intro z hz
  apply subset_closure
  exact Or.inr (mem_iUnion.mpr ⟨[i], mem_iUnion.mpr
    ⟨by simp, mem_iUnion.mpr
      ⟨restarted_child_active _ _ _ hl hi, hz⟩⟩⟩)

theorem stageMean_constant_on_component (C : UnroutedCaller)
    (hl : ∀ i, CellIndex C.node.domain (halfLayer C.node.domain C.node.mean C.node.field) i →
      (halfLayer C.node.domain C.node.mean C.node.field).label i =
        (C.node.mean - 1) * heightGap ∨
      (halfLayer C.node.domain C.node.mean C.node.field).label i =
        (C.node.mean + 1) * heightGap)
    (k : Fin 2) {x y : ℂ} (hx : x ∈ points C.node.domain \ stageTrace C k)
    (hy : y ∈ connectedComponentIn (points C.node.domain \ stageTrace C k) x) :
    stageMean C k x = stageMean C k y := by
  let A := halfLayer C.node.domain C.node.mean C.node.field
  have hsub : points C.node.domain \ stageTrace C k ⊆ points C.node.domain \ A.trace :=
    fun _ hz => ⟨hz.1, fun hzA => hz.2 (firstLayer_subset_stageTrace C k hzA)⟩
  have hxA := hsub hx
  have hyA := connectedComponentIn_mono x hsub hy
  have hfirst := layer_readers_constant_on_component C.node.domain A hxA hyA
  by_cases hk : k.val = 0
  · simp only [stageMean, hk, ite_eq_left]
    exact congrArg (fun a => a - C.node.mean * heightGap) hfirst.2
  · have hk1 : k = 1 := Fin.ext (by omega)
    subst k
    obtain ⟨i, hxi⟩ := P202.exists_cell hxA
    have hi := P202.index_of_mem hxi
    have hindex := cellIndexAt_of_mem hxi
    have hyindex : cellIndexAt C.node.domain A y = i := hfirst.1.symm.trans hindex
    let W := cell C.node.domain A i
    let B := halfLayer W (A.label i / heightGap) (restrictField W C.node.field)
    have hT : B.trace ⊆ stageTrace C 1 := secondLayer_subset_stageTrace C hl i hi
    have hcW : connectedComponentIn (points C.node.domain \ stageTrace C 1) x ⊆ points W := by
      rw [cell_eq_component_at hxi]
      exact connectedComponentIn_mono x hsub
    have hcB : connectedComponentIn (points C.node.domain \ stageTrace C 1) x ⊆
        points W \ B.trace := by
      intro z hz
      exact ⟨hcW hz, fun hzB => (connectedComponentIn_subset _ _ hz).2 (hT hzB)⟩
    have hxB : x ∈ points W \ B.trace := hcB (mem_connectedComponentIn hx)
    have hyB : y ∈ connectedComponentIn (points W \ B.trace) x :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx) hcB hy
    have hsecond := (layer_readers_constant_on_component W B hxB hyB).2
    simp only [stageMean, show (1 : Fin 2).val ≠ 0 by decide]
    dsimp only [A] at hindex hyindex
    rw [hindex, hyindex]
    exact congrArg (fun a => a - C.node.mean * heightGap) hsecond

end CriticalFK.P221
