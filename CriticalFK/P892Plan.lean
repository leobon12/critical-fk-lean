import CriticalFK.P892Shift
import CriticalFK.P892Inner
import CriticalFK.P889Plan

/-! The atlas task separates into three welding-specific obligations and
five shared obligations already identified by P719/P889. The latter are
explicit dependencies, not completed lemmas or additional assumptions.
The final assembly has exactly the requested conclusion. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P892
open S49 ST3 P719 P721

/-- Shared one-round integration laws, already assigned as P719.Gap1
to P888. The interface is in P719PlanDefs.RoundLaw, with the root
and conditional cell integrals and null-perimeter avoidance. -/
def GapRoundLaw : Prop := P719.Gap1

/-- Shared quantitative exhaustion, already assigned as P719.Gap3
to P890. Reuse its completed theorem when available. This is the
abstract depth induction and E2_success contraction, including
E1_marks truncation and the passage to every positive perimeter. -/
def GapExhaustion : Prop := P719.Gap3

/-- Shared cell-field coordinates, exactly P889.Gap1 (P889Plan).
Use CellFields and P889.cellIncl with its spherical boundary values,
P468.cell_charted, P607.mark_in_half, and chg_comp as explained there.
No welding or loop comparison belongs to this dependency.
Estimated 200--350 lines, or one line from that completed gap. -/
def GapCellFields : Prop := P889.Gap1

/-- Shared occurrence matching along a finite cut tree, exactly
P889.Gap2 (P889Plan). Use Reads.split, P611Nodes and P612.pull_spec.
Retain the occurrence injection, the even boundary and actual cell
chart; depths and critical lengths are handled in other obligations.
Estimated 450--600 lines, or one line from that completed gap. -/
def GapCellLoops : Prop := P889.Gap2

/-- Shared deterministic Jordan-interior and depth transport, exactly
P889.Gap3 (P889Plan). Use P613.nested_image_inside and depth_ne_top.
The injection of occurrences preserves all ancestors; an exposed
boundary adds one, giving strict depth decrease at even levels.
Estimated 250--400 lines, or one line from that completed gap. -/
def GapOrder : Prop := P889.Gap3

/-- Build welded arcs only on a boundary exposed in this finite round.
Use P438.U4_weldable_of, P626.cells_inherit, Weldable2.inner/outer,
P436.chord_cover/ray_cover/contact_null and P291.crit_local/cg_chart.
Intersect the two lists off contacts, then exhaust all finite path
levels; the contacts are inner-null, not just two endpoints.
P892.atlas_of_witness makes one regular inner chart sufficient. -/
def GapExposed : Prop := S41.C1 → S41.C2 → ∀ R : Reader, Reads R →
  ∀ᵐ p ∂markedLaw, ∀ s σ, p ∈ At s σ →
    ∀ i : Occurrence (view R p).2, Eligible (view R p) i →
      P889.Boundary (P889.cellIncl s σ p) (occurrenceLoop i) →
        HasAtlas (view R p).1 (occurrenceLoop i)

/-- Transport an atlas through a disk embedding, using actual chg
equalities. Compose its FlatSide maps; continuity/injectivity are
needed only over the child loop, a compact subset of the open disk.
Pull a parent inner chart back by the local inverse of f to transfer
RegularLength and nullness, then use map_map on supported measures.
P889.ringChart_comp supplies the forward chart. No comparison of
opposite-side circular measures is used. -/
def GapTransport : Prop := ∀ (h k : PField) (f : ℂ → ℂ),
  P889.DiskMap f → k = chg 2 pWin f h →
  ∀ L M : Loop, L.IsSimple → L.trace ⊆ pt '' points pWin →
    S08.surroundsZero L → M.IsSimple → M.trace ⊆ pt '' points pWin →
    S08.surroundsZero M → f '' inside M = inside L →
    L.trace = pt '' (f '' flat M.trace) →
    HasAtlas k M → HasAtlas h L

/-- Completion measurability of atlas failure. P892.atlas_iff_witness
replaces the universal inner-chart clause by a Boolean combination
of two existential predicates. Code open windows/edges and continuous
holomorphic flat charts in standard Borel spaces, including their CG
tests and pushed measure equality. Use analytic-set measurability
and countable occurrence enumeration as in P891Plan; do not assert
Borelness of a projection. -/
def GapMeasurable : Prop := ∀ (n : ℕ) (a b : ℝ), 0 < a → a < b →
  ∀ μ : Measure Core, SFinite μ →
    NullMeasurableSet (failure HasAtlas n a b) μ

theorem atlas_failure_regular (hm : GapMeasurable) :
    FailureRegular HasAtlas where
  nullMeasurable := hm
  shift _h _L hs hsub _h0 c := atlas_shift_iff hs hsub c

theorem atlas_propagates (hc : GapCellFields) (hl : GapCellLoops)
    (ho : GapOrder) (he : GapExposed) (ht : GapTransport)
    (c1 : S41.C1) (c2 : S41.C2) (R : Reader) (hR : Reads R) :
    Propagates R HasAtlas := by
  filter_upwards [hc R, hl c1 c2 R hR, he c1 c2 R hR] with p hp hloops hexposed
  intro s σ hAt
  have hcell := hp s σ hAt
  obtain ⟨hy, hz, e, hmatch, halt, heven⟩ := hloops s σ hAt
  refine ⟨P889.mass_le hcell.map.conf hcell.good hcell.field, ?_⟩
  intro i hi
  rcases halt i hi with hb | ⟨j, rfl⟩
  · exact Or.inl (hexposed s σ hAt _ hi hb)
  · obtain ⟨hj, hle, hlt, himage⟩ := ho _ _ _ hcell.map hy hz e hmatch j hi
    refine Or.inr ⟨j, hj, hle, fun h => hlt (heven h), ?_, ?_⟩
    · exact P889.loopArea_transport hcell.map.conf hcell.good hcell.field
        hj.1 hj.2.1 himage
    · exact ht _ _ _ hcell.map hcell.field _ _ hi.1 hi.2.1 hi.2.2
        hj.1 hj.2.1 hj.2.2 himage (hmatch j)

theorem Gap1_plan (laws : GapRoundLaw) (exhaust : GapExhaustion)
    (fields : GapCellFields) (loops : GapCellLoops) (order : GapOrder)
    (exposed : GapExposed) (transport : GapTransport)
    (measurable : GapMeasurable) : CriticalFK.P721.Gap1 := by
  intro c1 c2 read reach success marks
  obtain ⟨R, hR⟩ := read
  exact exhaust reach success marks R HasAtlas (laws c1 c2 R hR)
    P889.core_geometry
    (atlas_propagates fields loops order exposed transport c1 c2 R hR)
    (atlas_failure_regular measurable)

end CriticalFK.P892

#print axioms CriticalFK.P892.atlas_propagates
#print axioms CriticalFK.P892.Gap1_plan
