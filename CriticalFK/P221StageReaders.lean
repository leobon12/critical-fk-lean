import CriticalFK.P221RawReads
import CriticalFK.P221StageLabels

/-! The two S11 physical mean readers are the means of the actual raw
component fields, including when a caller restarts past a stopping height. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem stageMean_of_raw_cell (C : UnroutedCaller) (k : Fin 2)
    (a : List ℕ) (ha : a.length = k.val + 1) {x : ℂ}
    (hx : x ∈ points (sweepNode C.node.domain C.node.mean C.node.field a).domain) :
    stageMean C k x =
      (sweepNode C.node.domain C.node.mean C.node.field a).mean * heightGap -
        C.node.mean * heightGap := by
  let A := halfLayer C.node.domain C.node.mean C.node.field
  by_cases hk : k.val = 0
  · have hlen : a.length = 1 := by omega
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hlen
    change x ∈ points (cell C.node.domain A i) at hx
    have hm := P202.layerMean_of_mem hx
    simp only [stageMean, hk, ite_eq_left]
    change layerMean C.node.domain A x - _ = A.label i / heightGap * heightGap - _
    rw [hm, div_mul_cancel₀ _ heightGap_pos.ne']
  · have hk1 : k = 1 := Fin.ext (by omega)
    subst k
    obtain ⟨i, j, rfl⟩ : ∃ i j, a = [i, j] := by
      cases a with
      | nil => simp at ha
      | cons i a =>
        have hlen : a.length = 1 := by simpa using ha
        obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hlen
        exact ⟨i, j, rfl⟩
    let D := cell C.node.domain A i
    let B := halfLayer D (A.label i / heightGap) (restrictField D C.node.field)
    change x ∈ points (cell D B j) at hx
    have hxi : x ∈ points (cell C.node.domain A i) := (P214.cell_subset D B j hx).1
    have hindex := cellIndexAt_of_mem hxi
    simp only [stageMean, show (1 : Fin 2).val ≠ 0 by decide]
    dsimp only [A] at hindex
    rw [hindex]
    change layerMean D B x - _ = B.label j / heightGap * heightGap - _
    rw [P202.layerMean_of_mem hx, div_mul_cancel₀ _ heightGap_pos.ne']

/-- Every observed component has the domain and mean of a fresh raw child.
The result uses the full component, not an arbitrary local restriction. -/
theorem stage_component_reader (C : UnroutedCaller)
    (hconn : IsPreconnected (points C.node.domain))
    (hgood : ∀ a : List ℕ,
      (points (sweepNode C.node.domain C.node.mean C.node.field a).domain).Nonempty →
      P211.DW (sweepNode C.node.domain C.node.mean C.node.field a).domain ∧
        P211.Good (sweepNode C.node.domain C.node.mean C.node.field a).domain
          (halfLayer (sweepNode C.node.domain C.node.mean C.node.field a).domain
            (sweepNode C.node.domain C.node.mean C.node.field a).mean
            (sweepNode C.node.domain C.node.mean C.node.field a).field)
          ((sweepNode C.node.domain C.node.mean C.node.field a).mean * heightGap)
          heightGap heightGap)
    (hread : ∀ a : List ℕ,
      (points (sweepNode C.node.domain C.node.mean C.node.field a).domain).Nonempty →
      P211.Reads (sweepNode C.node.domain C.node.mean C.node.field a).domain
        ((sweepNode C.node.domain C.node.mean C.node.field a).mean * heightGap)
        (sweepNode C.node.domain C.node.mean C.node.field a).field)
    (k : Fin 2) {x : ℂ} (hx : x ∈ points C.node.domain \ stageTrace C k) :
    ∃ D : Window, P211.DW D ∧
      points D = connectedComponentIn (points C.node.domain \ stageTrace C k) x ∧
      P211.Reads D (stageMean C k x + C.node.mean * heightGap)
        (restrictField D C.node.field) := by
  have hC : (points C.node.domain).Nonempty := ⟨x, hx.1⟩
  have hl : ∀ i, CellIndex C.node.domain (halfLayer C.node.domain C.node.mean C.node.field) i →
      (halfLayer C.node.domain C.node.mean C.node.field).label i =
        (C.node.mean - 1) * heightGap ∨
      (halfLayer C.node.domain C.node.mean C.node.field).label i =
        (C.node.mean + 1) * heightGap := by
    intro i hi
    have hh := (hgood [] hC).2.lab i hi
    simpa only [sweepNode, List.foldl_nil, rootNode, sub_mul, add_mul, one_mul] using hh
  have htrace : rawDrawing C.node.domain C.node.mean C.node.field (k.val + 1) =
      stageTrace C k := rawDrawing_eq_drawn_two _ _ _ hC hl _ (by omega)
  have hxraw : x ∈ points C.node.domain \
      rawDrawing C.node.domain C.node.mean C.node.field (k.val + 1) := htrace ▸ hx
  obtain ⟨a, ha, hxa⟩ := raw_complement_covered _ _ _ _ x hxraw
  obtain ⟨y, hy, he⟩ := raw_node_is_component C.node.domain C.node.mean C.node.field
    hconn (fun a ha => (hgood a ha).2.closure)
    (fun a ha => (hgood a ha).2.frontier) a ⟨x, hxa⟩
  have hxy : x ∈ connectedComponentIn
      (points C.node.domain \ rawDrawing C.node.domain C.node.mean C.node.field a.length) y :=
    he ▸ hxa
  have he' := he.trans (connectedComponentIn_eq hxy)
  rw [ha, htrace] at he'
  refine ⟨_, (hgood a ⟨x, hxa⟩).1, he', ?_⟩
  have hr := hread a ⟨x, hxa⟩
  rw [P211.field_restrict] at hr
  have hm := stageMean_of_raw_cell C k a ha hxa
  have hm' : stageMean C k x + C.node.mean * heightGap =
      (sweepNode C.node.domain C.node.mean C.node.field a).mean * heightGap := by linarith
  rw [hm']
  exact hr

end CriticalFK.P221
