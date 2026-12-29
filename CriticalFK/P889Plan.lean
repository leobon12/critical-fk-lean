import CriticalFK.P889Transport

/-! Independent analytic, cut-tree, and Jordan-order parts of P719.Gap2.
Finite depth, positive area, and the field/area assembly are proved. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P889
open S49 ST3 P719

/-- The actual marked cell inclusion is conformal and carries the field.
Use P468.cell_charted (P468Nodes), the inverse mark in `content`, and
the diskChart/rootChart pair (P612RootChart). Restrict cellIncl by
cellIncl_open and use P603.conf_rootH and chg_comp. P607.mark_in_half
and P291.ag_chart give the full
event and critical goodness. No loop matching or boundary extension is
needed. -/
def Gap1 : Prop := ∀ R : Reader, ∀ᵐ p ∂markedLaw,
  ∀ s σ, p ∈ At s σ → CellFields R s σ p

/-- Follow occurrences through one cut tree, retaining the actual chart.
Use Reads.split/inside, P611.next_bead/node_next/cell_next (P611Nodes),
P611.withEdge_spec (P611Loop), and P612.pull_spec (P612Pull).
Compose the occurrence restrictions along the selected path. A parent
loop surrounding the mark either is the even boundary or survives in
the final cell. This asks for trace matching, not depths or area. -/
def Gap2 : Prop := S41.C1 → S41.C2 → ∀ R : Reader, Reads R →
  ∀ᵐ p ∂markedLaw, ∀ s σ, p ∈ At s σ →
    let y := view R p
    let z := view R (content s σ p)
    let f := cellIncl s σ p
    DiskLoops y.2 ∧ DiskLoops z.2 ∧
    ∃ e : Occurrence z.2 ↪ Occurrence y.2,
      Matches y.2 z.2 f e ∧
      (∀ i, Eligible y i → Boundary f (occurrenceLoop i) ∨ ∃ j, e j = i) ∧
      (Even σ.length → ∃ i, Eligible y i ∧ Boundary f (occurrenceLoop i))

/-- A disk embedding preserves Jordan interiors and ancestor order.
Adapt P613.nested_image_inside (P613NestedGeometry), restricting to the
compact closure of the child loop's interior inside D; the chart need
not extend to the unit circle. Its value at zero transfers surrounding.
Inject ancestor occurrences with e; an exposed boundary adds one more.
Use P613.depth_ne_top (P613Depth) for strictness of finite encards. -/
def Gap3 : Prop := ∀ (y z : Core) (f : ℂ → ℂ),
  DiskMap f → DiskLoops y.2 → DiskLoops z.2 →
  ∀ e : Occurrence z.2 ↪ Occurrence y.2, Matches y.2 z.2 f e →
  ∀ j, Eligible y (e j) →
    Eligible z j ∧
    depth z.2 (occurrenceLoop j) ≤ depth y.2 (occurrenceLoop (e j)) ∧
    ((∃ i, Eligible y i ∧ Boundary f (occurrenceLoop i)) →
      depth z.2 (occurrenceLoop j) < depth y.2 (occurrenceLoop (e j))) ∧
    f '' inside (occurrenceLoop j) = inside (occurrenceLoop (e j))

theorem Gap2_plan (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) :
    CriticalFK.P719.Gap2 := by
  intro c1 c2 _marks R hR G hG
  refine ⟨core_geometry, ?_⟩
  have hcells := P607.ae_mark (hG.cells c1 c2)
  filter_upwards [g1 R, g2 c1 c2 R hR, hcells] with p hp hloops hg
  intro s σ hAt
  have hc := hp s σ hAt
  obtain ⟨v, hv, hmark⟩ := hAt
  obtain ⟨hy, hz, e, he, halt, heven⟩ := hloops s σ ⟨v, hv, hmark⟩
  refine ⟨mass_le hc.map.conf hc.good hc.field, ?_⟩
  intro i hi
  rcases halt i hi with hb | ⟨j, rfl⟩
  · exact Or.inl (boundary_presentation hc hv (hg s σ v hv) hb)
  · obtain ⟨hj, hle, hlt, himage⟩ :=
      g3 _ _ _ hc.map hy hz e he j hi
    refine Or.inr ⟨j, hj, hle, fun h => hlt (heven h), ?_, ?_⟩
    · exact loopArea_transport hc.map.conf hc.good hc.field hj.1 hj.2.1 himage
    · exact presentation_transport hc.map.conf hc.field hj.1 hj.2.1 himage (he j)

end CriticalFK.P889

#print axioms CriticalFK.P889.Gap2_plan
