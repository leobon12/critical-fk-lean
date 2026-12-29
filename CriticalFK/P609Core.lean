import CriticalFK.P609Nst
import CriticalFK.P609Step

/-! P609: the facts from which `S49.E2_loops` follows, as closed propositions.
`L ψ` (P609Nst) are the nested loops of ψ; `TK .root one` (P609Tree) is the tree: trunk, lines in the beads, then the tree of P25 for ±2λ. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P609
open ST3 (LoopCollection Loop Occurrence occurrenceLoop mapCollection)
open CriticalFK.P25 CriticalFK.P25.Tr CriticalFK.P201
open CriticalFK.S44 (Duo Node bead cell cellValue duoLaw loopLayer)
open CriticalFK.S49 (LoopsBy withEdge nodeLists)

/-! ## The tree -/

/-- The tree of the whole surface. -/
abbrev Tr0 : Tr := TK .root one
/-- The field in a chart. -/
abbrev pr (f : SphereMap) (u : HField) : HField := pullAdd hWin (localCoord f) (fun _ => 0) u
/-- The tree without the part below `ν`. -/
def cut (ν : Nd) (ω : Om) : Om := fun μ => if ∃ κ, μ = κ ++ ν then default else ω μ

/-- **Fresh copies**: given everything which is not below `ν`, the part below `ν` with the field in the chart of `ν` is a new tree with its field. -/
def Fresh : Prop := ∀ N : Kernel Om HField, Ker .root one N → ∀ ν : Nd, ∃ N' : Kernel Om HField, Ker (sta .root ν) one N' ∧
  ((Tr0.P ⊗ₘ N).restrict {q | q.1 ∈ Tr0.ex ν}).map (fun q => (cut ν q.1, (sb ν q.1, pr (Tr0.ch ν q.1) q.2))) =
    ((Tr0.P.restrict (Tr0.ex ν)).map (cut ν)).prod ((TK (sta .root ν) one).P ⊗ₘ N')

/-- The final cells of the tree of the kind `k` are the cells of the two-valued set of `u`, with their values. -/
def Mt (k : Kn) (ω : Om) (u : HField) : Prop :=
  (∀ ν, (TK k one).bd (Nn k) ω ν → ∃ n, S10.CellIndex dWin (loopLayer u) n ∧
    points (S10.cell dWin (loopLayer u) n) = P460.dsk '' V ((TK k one).ch ν ω) ∧ (loopLayer u).label n = (sta k ν).val.1) ∧
  ∀ n, S10.CellIndex dWin (loopLayer u) n → ∃ ν, (TK k one).bd (Nn k) ω ν ∧
    points (S10.cell dWin (loopLayer u) n) = P460.dsk '' V ((TK k one).ch ν ω)

/-- **The layer at every node with zero boundary values** (the root; the disks of value 0). -/
def TreeLayer : Prop := ∀ N : Kernel Om HField, Ker .root one N → ∀ᵐ q ∂Tr0.P ⊗ₘ N, ∀ ν, (sta .root ν).val = (0, 0) → q.1 ∈ Tr0.ex ν →
  Mt (sta .root ν) (sb ν q.1) (pr (Tr0.ch ν q.1) q.2)

/-- `ν` is a disk which the line of a bead on the side `s` cuts off at the old side (`e`: bead of even level). -/
def IsDisk (s : Side) (e : Bool) (ν : Nd) : Prop := ∃ i μ, ν = i :: μ ∧ sta .root μ = .bd s e ∧ i.1 = s

/-- The chart of a vertex of S44 is the chart of the node `ν`, up to a dilation. -/
def SameChart (v : Node) (ν : Nd) (ω : Om) : Prop := ω ∈ Tr0.ex ν ∧ ∃ a : ℝ, 0 < a ∧ EqOn v.chart (Tr0.ch ν ω ∘ dilation a) (closure half)

/-- **The surfaces of S44 are the nodes of the tree.** -/
def SameNodes : Prop := ∀ N : Kernel Om HField, Ker .root one N → ∀ᵐ z ∂S41.D2.prod (Tr0.P ⊗ₘ N),
  let x : Duo := (z.1, z.2.2)
  (∀ s σ v, σ ≠ [] → bead s x σ = some v → ∃ ν, sta .root ν = .bd s (decide (Even σ.length)) ∧ SameChart v ν z.2.1) ∧
  (∀ s σ v, cell s x σ = some v → ∃ ν, IsDisk s (decide (Even σ.length)) ν ∧ SameChart v ν z.2.1) ∧
  ∀ s e ν, IsDisk s e ν → z.2.1 ∈ Tr0.ex ν → ∃ σ v, decide (Even σ.length) = e ∧ cell s x σ = some v ∧ SameChart v ν z.2.1

/-! ## Nested loops in charts -/

/-- **Covariance under a random chart** which is independent of the field: the nested loops of a field `K` on the region of the chart, with the boundary
value `c`, are the images of the loops `L k`, if `K` is `k + c` in this chart. (For one fixed chart: `P38ConformalLocal`, `P38ConformalReadout`.) -/
def RandomChart : Prop := ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (F : Ω → SphereMap), IsProbabilityMeasure P →
  (∀ ω, Gd (F ω)) → (∀ z ∈ H, Measurable fun ω => localCoord (F ω) z) → ∀ c : ℝ, ∀ᵐ q ∂P.prod P460.zeroLaw,
    ∀ (W : Window) (K : Fld W), points W = P460.dsk '' V (F q.1) →
      pullAdd hWin (fun z => P460.dsk (localCoord (F q.1) z)) (fun _ => 0) K = shift q.2 c →
      LoopsBy (F q.1) (closure half) (closure (F q.1 '' half)) (mapCollection TT' (P38.nestingCollectionReader W c K)) (L q.2)

/-- Loops in the closure of a disk on the side `s` with the value `cv s e`: on even levels the boundary is a loop, too. -/
def Lc (s : Side) (e : Bool) (ψ : HField) : LoopCollection := if e then withEdge (L (shift ψ (-cv s e))) else L (shift ψ (-cv s e))

/-- The loops `Γ` in the closed region of the chart `f`, read in this chart, are `Δ`. -/
abbrev Seen (f : SphereMap) (Γ Δ : LoopCollection) : Prop := LoopsBy f (closure half) (closure (f '' half)) Γ Δ

/-- **The loops in the disks of the tree.** -/
def TreeCells : Prop := ∀ N : Kernel Om HField, Ker .root one N → ∀ᵐ q ∂Tr0.P ⊗ₘ N, ∀ s e ν, IsDisk s e ν → q.1 ∈ Tr0.ex ν →
  Seen (Tr0.ch ν q.1) (L q.2) (Lc s e (pr (Tr0.ch ν q.1) q.2))

/-! ## The same for the surfaces of S44 -/

/-- The charts are homeomorphisms up to the boundary. -/
def Charts : Prop := ∀ᵐ x ∂duoLaw, (∀ s σ v, bead s x σ = some v → Gd v.chart) ∧ ∀ s σ v, cell s x σ = some v → Gd v.chart
/-- Every loop is in the closure of a disk. -/
def Cover : Prop := ∀ᵐ x ∂duoLaw, ∀ i : Occurrence (L x.2), ∃ s σ v, cell s x σ = some v ∧ (occurrenceLoop i).trace ⊆ closure (v.chart '' half)
/-- The loops in the disks. -/
def Cells : Prop := ∀ᵐ x ∂duoLaw, ∀ s σ v, cell s x σ = some v → Seen v.chart (L x.2) (Lc s (decide (Even σ.length)) v.duo.2)
/-- A loop in a bead (or in the whole surface) is in exactly one of the pieces. -/
def Place : Prop := ∀ᵐ x ∂duoLaw, ∀ s σ v, bead s x σ = some v → ∀ i : Occurrence (L x.2), (occurrenceLoop i).trace ⊆ closure (v.chart '' half) →
  ∃! q : Side × ℕ, ((nodeLists s σ.length v q.1).out q.2).isSome ∧
    (occurrenceLoop i).trace ⊆ closure ((v.chart ∘ ((nodeLists s σ.length v q.1).piece q.2).F) '' half)
/-- The loops in the beads are a Borel function of the surface of the bead. -/
def Beads : Prop := ∃ B : Side → ℕ → Duo → LoopCollection, (∀ s n, Measurable (B s n)) ∧ (∀ s n y, Sm (B s n y)) ∧
  ∀ᵐ x ∂duoLaw, ∀ s σ v, σ ≠ [] → bead s x σ = some v → Seen v.chart (L x.2) (B s σ.length v.duo)

end CriticalFK.P609
