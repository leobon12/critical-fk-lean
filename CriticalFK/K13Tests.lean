import CriticalFK.K13Borel
import CriticalFK.P1637Defs

/-! K13: the acceptance tests (A), second part, and (B). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.K13

/-- What the chart `marks` shows without the tree: state, loops, central loop with its colour, height. -/
def seen (v : Input) : I01.MarkedTarget := (I01.viewOf .marks v).1

theorem seen_measurable : Measurable seen := (P1602.viewOf_measurable .marks).fst

/-- The sphere of Λ has the class of the marked critical sphere (so the marks are different, and `seen` shows all that the colours read). -/
def OnSphere (Λ : Measure Input) : Prop := Λ.map (fun v => v.2.1.1) ≪ S09.sphereMarkedLaw

/-- **Test (A), corollary for two surfaces**: a version of the conditional law of tree and places given the marked sphere for Λ' serves for Λ too, if
the sphere of Λ has the smaller class. Nothing else of the two surfaces is compared; they may have different kinds and sizes.
Proof: `determines_countable` for the pair gives one function F. The law of J' given the marked sphere is the painted kernel in both (`field`); it
reads `seen` only. Given these, F sees the charts, and sources, targets, ρ by length (`fresh`). Doubtful is only the choice of the charts: two
charts of one caller differ by a Möbius map m of the disk (`charts`, `ValidQuantumChart`), m carries length to length (P157.move_ae), and
`S07.branchInField` commutes with m almost surely for fresh ends (S44.R_coupling, P185, the change of chart in P650); then tour and labels
are the same. -/
def SameKernel : Prop :=
  ∀ (Λ Λ' : Measure Input), IsFiniteMeasure Λ → IsFiniteMeasure Λ' → OnSphere Λ → OnSphere Λ' → HasExploration Λ → HasExploration Λ' →
    Λ.map seen ≪ Λ'.map seen → ∀ Θ : Kernel I01.MarkedTarget (S12.PrimaryInput × I01.Placements), IsMarkovKernel Θ →
      Λ'.map (I01.viewOf .marks) = Λ'.map seen ⊗ₘ Θ → Λ.map (I01.viewOf .marks) = Λ.map seen ⊗ₘ Θ

/-- **Test (A), corollary**: ONE conditional law of tree and places given the marked sphere for all surfaces of all kinds. This is
`P1621.CommonTree` (the false half of `P701.Gap2`) with the clause as hypothesis, and with the places of the cells in addition. -/
def OneTreeLaw : Prop :=
  ∃ Θ : Kernel I01.MarkedTarget (S12.PrimaryInput × I01.Placements), IsMarkovKernel Θ ∧
    ∀ (κ : I01.SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : I01.RawSurfaceData Ω), I01.IsSurface κ x → HasExploration (I01.inputLaw x) →
      (I01.inputLaw x).map (I01.viewOf .marks) = (I01.inputLaw x).map seen ⊗ₘ Θ

/-- The input law of the pair of fans Φ with the embedding K. -/
def builtLaw {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : S48.TreeSpace Ω} (Φ : S48.FanSpace T Z)
    (K : Kernel (P1637.Core Z) I01.EmbeddedPart) : Measure Input :=
  (P1637.coreLaw Φ ⊗ₘ K).map fun s => (P1637.coreTree Φ s.1,s.2)

/-- **Test (B)**: there is a surface with the clause. Tree space, fans and embedding are chosen here; the clause does not hold for every K with
`P1637.IsEmbedding Φ K`, because `Welded` does not fix the conformal structure.
Construction (paper, Sections 5.16--5.18): T of `P650Defs` (one sample = disk, target, zero-boundary field `w.1.2.2` with nested loops `nst`),
fans of S48, K = the conformal welding of the two root disks (P1699). J' = the field whose loops are those of E, with the direction bit of the
positive caller which finds the loop, blue side 0 modulo 4, central direction = the coin `q.1`. Charts: resampled in their class as in `P650.dsk`.
ρ = the point where the label 0 of both rooted disks lies (`S48.Welded`). To show:
(1) J' given sphere and marks is the painted kernel: directions are fair coins which are independent of all disks and loops (P650.Gap4, `S44.Q13_fresh`);
(2) at each node the branch of the sample is the branch in J': both read the loops which they touch, with their directions (`SignedExplorationSpec`, third
clause), and after a pinch the branch towards the next target goes on (S44.R_coupling);
(3) a fresh negative piece is a return of S10 (S10.P6_7, D6.6), a positive one the inside of a wall;
(4) `core` and `placed` are the closed cell: `P1637.Fits.cells`, and late descendants are dense (`StepGeometry`, `S48.TreeMesh`). -/
def RealizedExists : Prop :=
  ∃ (Ω Z : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z) (T : S48.TreeSpace Ω)
    (Φ : S48.FanSpace T Z) (K : Kernel (P1637.Core Z) I01.EmbeddedPart),
    S48.IsDiskTree T ∧ S48.IsFan Φ ∧ Φ.start = none ∧ P1637.IsEmbedding Φ K ∧ HasExploration (builtLaw Φ K)

end CriticalFK.K13
