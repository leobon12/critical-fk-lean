import CriticalFK.P990Data

/-! Independent parts of the proof of `P609.Gap7`.
The global simplicity correction and the assembly are proved. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P990
open ST3 (LoopCollection)
open S44 (Duo)
open P609 (Seen Sm L)

/-- **Measurable charts of descendant disks.** Retain the chart in the
construction of `P467.row` (`P467Row`, `P467Sel`), then restart at level `n`.
Use the measurable selected uniformizations `P467.Sl`, the canonical
permutation in `P467Num`, and the dilation in `P467Nrm`. Regard each chart as
a continuous self-map of the compact closed half-plane. Induction and
`P467.tree_ok`, `P467.bead_mb`, `P467.cell_mc` give `Models`.
Only geometric charts and fields occur here; no loop selection. -/
def Gap1 : Prop := S41.C2 → ∃ d : Side → ℕ → Duo → DiskFamily,
  (∀ s n, Measurable (d s n)) ∧ Models d

/-- **A loop is in a unique descendant disk.** Start with `Cover` and
compare the covering disk address with the bead address. Disks on different
sides or in different branches have disjoint interiors. A simple loop in
both closures must be their common boundary; Jordan-domain uniqueness
excludes this for disjoint half-plane domains. Use `Place` at the first
different branch, `P468.cutList_entry`, and `L_sm`, `L_in` from `P609Nst`.
This is purely geometric and independent of the measurable codes. -/
def Gap2 : Prop := S43.U6_1a → S41.C2 → P609.Charts → P609.Cover →
  P609.Place → DescendantPartition

/-- **Borel countable assembly of transported loops.** Build the counting
measure of the image of each `Lc` under the coded continuous chart, sum over
addresses, and apply `P13.recoverCollection`. Image loops are read from their
compact traces by `P38.compactJordanReader` (`P38CompactMeas`). On `Fits`,
injectivity gives simple image loops and the address partition gives their
multiplicities. The inverse of `f` on its compact image is uniformly
continuous, so the pulled-back collection is locally finite. This uses no
bead recursion or stochastic geometry. -/
def Gap3 : Prop := S43.U6_1a → ∃ A : Side → ℕ → DiskFamily → LoopCollection,
  (∀ s n, Measurable (A s n)) ∧
  ∀ s n f Γ d, P25.Gd f → Sm Γ → Fits s n f Γ d → Seen f Γ (A s n d)

theorem Gap7_plan (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) : P609.Gap7 := by
  intro h c2 hC hV hD hP
  obtain ⟨d, md, hd⟩ := g1 c2
  obtain ⟨A, mA, hA⟩ := g3 h
  apply beads_of_raw c2
  refine ⟨fun s n y => A s n (d s n y), fun s n => (mA s n).comp (md s n), ?_⟩
  filter_upwards [fits_of_models hd (g2 h c2 hC hV hP) hD, hC]
    with x hx hCx
  intro s σ v hσ hv
  exact hA s σ.length v.chart (L x.2) (d s σ.length v.duo)
    (hCx.1 s σ v hv) (P609.L_sm x.2) (hx s σ v hσ hv)

end CriticalFK.P990
