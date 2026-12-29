import CriticalFK.P1008Matching

/-! Occurrence transport is proved. The remaining independent tasks are
localization through the cut tree and identification of a spherical rim. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1008
open S49 ST3 P719 P889

/-- Localize a surrounding occurrence through the selected cut components.
Use `Reads.split`, `P611.next_bead/node_next/cell_next`, and the simple
Jordan pocket geometry in `P436Pieces` and `P611Piece`. Distinct pocket
interiors are disjoint, so a loop surrounding the mark follows its path.
At the last cell `withEdge_spec` leaves exactly the spherical rim.
Trace injectivity (`P613.occurrence_trace_injective`) identifies any given
matching injection with the constructed restriction. -/
def Gap1 : Prop := S41.C1 → S41.C2 → ∀ R : Reader, Reads R →
  ∀ᵐ p ∂markedLaw, ∀ s σ, p ∈ At s σ →
    ∀ e : Occurrence (view R (content s σ p)).2 ↪ Occurrence (view R p).2,
      Matches (view R p).2 (view R (content s σ p)).2 (cellIncl s σ p) e →
      ∀ i, Eligible (view R p) i →
        Rim s σ p (occurrenceLoop i) ∨ ∃ j, e j = i

/-- Identify any simple spherical rim lying strictly inside the root disk.
Use `P615.lines_ok` with the trivial class to obtain weldability, and
compose `P611.piece_inj` along the path. `P468.cell_cont/cell_charted`
and `P612.rootChart_closed` give the closed disk chart; `P615.cell_eq`
identifies its interior. Its center is the mark, which proves surrounding
and excludes zero from the rim. This task uses no loop reader or occurrence
localization, and no depth or area theorem. -/
def Gap2 : Prop := S41.C1 → S41.C2 →
  ∀ᵐ p ∂markedLaw, ∀ s σ, p ∈ At s σ → ∀ L : Loop,
    L.IsSimple → L.trace ⊆ S43.disk 1 → Rim s σ p L →
      (L.trace ⊆ pt '' points pWin ∧ S08.surroundsZero L) ∧
      Boundary (cellIncl s σ p) L

theorem Gap2_plan (g1 : Gap1) (g2 : Gap2) : P889.Gap2 := by
  intro c1 c2 R hR
  filter_upwards [matching_ae c1 c2 R hR, g1 c1 c2 R hR, g2 c1 c2]
    with p hm h1 h2 s σ hp
  obtain ⟨hy, hz, ⟨e, he⟩, hr⟩ := hm s σ hp
  have hb (i : Occurrence (view R p).2) (hi : Rim s σ p (occurrenceLoop i)) :=
    h2 s σ hp (occurrenceLoop i) (hy.1.1 i) (hy.2 i) hi
  refine ⟨hy, hz, e, he, ?_, ?_⟩
  · intro i hi
    exact (h1 s σ hp e he i hi).imp (fun h => (hb i h).2) id
  · intro hn
    obtain ⟨i, hi⟩ := hr hn
    exact ⟨i, ⟨hy.1.1 i, (hb i hi).1⟩, (hb i hi).2⟩

end CriticalFK.P1008
#print axioms CriticalFK.P1008.Gap2_plan
