import CriticalFK.P1854Surface

/-! P1854: **the plan for `H18.RealizedExists`** (a surface with the clause of the exploration and the exact law, one embedding K). Data and facts: `P1854Defs`, `P1854Facts`. PROVED here without gaps: the numbers handed from the births to
their callers are fresh (`P1854Relabel`, `P1854Past`, `P1854Big`, `P1854Law`), two charts of one caller agree (`P1854Move`), the data fit the
scene (`P1854Fit`), their laws (`P1854Draw`), the tree is a random variable (`P1854Tree`), all clauses of `K13.IsExploration` (`P1854Surface`).
OPEN: the eight pieces below. They do not depend on each other but by the implications which are written in them. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1854
open I01 S48 P1637

/-- **Chain: the laws along one tape.** Induction on the address with `gift_snoc`. One step: the sample at a has no singular part to `P650.law`: root
turned by an independent mark (`P651.turn_law`), place of the first eligible target uniform on the window of the rim (P907, P910Law; `Rim.own`), field
free, spare variables fresh. For the child: disk by `P650.disks_of`, field by `P650.fresh_of`, both from `P650.Gap1`..`Gap4` (proved: P1717, P1718,
P1719, P1720). The path knows the position u of the target, so given all marks u is fixed and the kids are still independent critical disks: disintegrate
P650.law in u. CARE in `fresh`: the place of the parent and its disk are dependent, so `P650.FreshAll` is needed with the parent disk `w.1.1` added to
`P650.past`; the proof of P1720 gives it (`P1720.raw_law`: the known part `q0 w` contains the disk). Measurability: `P1719.shut_meas`, P912Rim,
`P655.ranked_meas`. -/
def Gap1 : Prop := ∀ a, ChainAt a

/-- **World: tree space and fan which read germ and tape.** Z = seeds with a fresh noise at every address, ζ = the seed. Node at a: the step of the sample
`smp ζ a`, coded by a standard Borel variable (`P1720.enc`, `P485.TreeExists_of` codes a step in the same way), and, for `T.shift`, an own tree of
steps for every kid, drawn from fresh noise given the disks of the kids WITH their nested loops (conditional law, `P191.noise`), not from the field: so the
nodes below are independent of it, as `IsFan` asks. T: `P485Exists`. Clauses of `IsFan`: marks and first target `P660.first_spec`, root disk
`P651.turn_law`, the disk of a kid `Fits`/`Nests` (P1718, P1723, P1724), last clause (redraw) from `ChainAt.free` in every generation as in
`P652Build`, `P652` (fan from a tree space). -/
def Gap2 : Prop := (∀ a, ChainAt a) → ∃ (Ω Z : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z)
  (T : TreeSpace Ω) (Φ : FanSpace T Z) (ζ : Z → Seed), IsWorld Φ ζ

/-- **Sides: the embedding with its scene.** K is the K of `P1816.embedding_mixed` (hypotheses S08.P5_9, S48.LengthAgreement, S02.CLE4SphereLaw), with the
welding maps kept (`P1699Joint`, `P1816Pair`): it reads coin, length and the two root disks with their loops only, and draws marks afterwards. Y = pairs
(q,E) with the welding. S: face = E.1; side b = frame ∘ map of the disk; germ = `(ζ (q.2.2 b)).1` (the root of the fan turned back by its mark,
`FanSpace.rooted`, is the root of the germ); J' = the sphere field with the central loop as wall 0 modulo 4 for blue, direction = coin, and the germ
fields inside. `field`: signs of a free field given its nested loops are fair coins, those of S02 on the sphere (`S02.CLE4SphereLaw`, S10 walls, `P705`
painted kernel, P1839Colour for the colours). `turned`: `P651.turn_law` for both root disks; the welded sphere sees t only through the common root.
`cells`: welding units of `Glued` and `P223.Fits`; `free`: K does not see marks and fields. -/
def Gap3 : Prop := ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z)
  (ζ : Z → Seed), IsWorld Φ ζ → ∃ K : Kernel (Core Z) EmbeddedPart, IsEmbedding Φ K ∧ P1816.MixedShown ((coreLaw Φ ⊗ₘ K).map Prod.snd) ∧
    ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (μ : Measure Y) (q : Y → Core Z) (E : Y → EmbeddedPart) (S : Y → Scene),
      IsReading Φ ζ K μ q E S

/-- **Nodes: what holds at all addresses.** The germ of one side with its tape has the law `seedLaw`, independent of the length (`IsScene.disks`, `free`), so
`ChainAt.sample` and `next` carry null sets of `P650.law ⊗ unif` to every address. `step`: `P650.assemble` and P1718 (`Fits`, `KidOK`), sizes
`P912.paths_ae`. `ray`: for every fixed r > 0 almost surely: `P1853.exists_diskSet` and `P494.scaleDisk_eq` (disk), P231Node (`GoodNode`),
`P475.ae_scaled` (units). `fork`: `S44.Q13_target`, `S44.Q13_fork` (`Continues`: path, trunk, loops after the cut), `S44.R_fork`, `S44.R_lists`; the
place on the piece is `Rim.own`; before the cut both targets see the same increments. Marks: `P652.marks_dense`, uniform numbers. All these statements of
S44 have proofs in the project; take them as hypotheses. -/
def Gap4 : Prop := (∀ a, ChainAt a) → ∀ Λ, IsScene Λ → ∀ᵐ p ∂Λ.prod tapesLaw, NodesAt p.1 p.2

/-- **Callers: births = callers of S10/S11.** Existence by induction on the address: a positive birth is the inside of a loop which the branch in the birth above
touches, so a wall of J' with the mean of `S07.LabelRule` (`K13.side_rule` gives `up`); a fresh negative piece has all of its rim new, so it is a return
(S10 `P6_7`, `D6_6`; P1853Tour `caller_over`, `present_over`, `root_over`). `valid` and `scalar`: compose `Shape.cells` with `StepFacts.fits` (area, length,
field of the kid) and `P223.Fits`. `once`: two births with one domain are equal, because a piece is strictly smaller. `onto`: every loop and every
return is found: the targets are dense, `P650.Gap8` (nested loops of a piece are those of the field), `S10.P6_7`; induction on the depth of the wall.
J' is as nice as the added field by `IsScene.field` and `sphere`: `P1853.field_ae`. -/
def Gap5 : Prop := ∀ Λ, IsScene Λ → (∀ᵐ p ∂Λ.prod tapesLaw, NodesAt p.1 p.2) → ∀ᵐ p ∂Λ.prod tapesLaw, CallersAt p.1 p.2

/-- **Charts: random variables with the right class.** On the good event `Cell S τ A n` says that the image of the disk at A is the domain of the caller n:
an event up to null sets (P227 `measurable_quantum`, `measurable_chart_embed`, P591 events of callers); hence `picks`, `numbers`, `root`; `touch` with
`IsScene.turned` (the turned scene with the second tapes has the same law) and the inverse of an injective chart (`P760.measurable_chartLabel`). `birth`: cut
the space into the countably many events {first address of n is A}; there disk and length have a density to `criticalDisk` by `ChainAt.free`, and the
field to the free field given the chart by `ChainAt.fresh` (`shown` has disk and map; P228, P231 for the mean). `nodes`: from `birth` as in
`P1853.slot_good`, `P1853.nodes_good` (`S44.R_jumpNodes`), the ends are uniform numbers by `P1854.endsOf_law`. -/
def Gap6 : Prop := (∀ a, ChainAt a) → ∀ Λ, IsScene Λ → (∀ᵐ p ∂Λ.prod tapesLaw, NodesAt p.1 p.2) → (∀ᵐ p ∂Λ.prod tapesLaw, CallersAt p.1 p.2) → ChartLaws Λ

/-- **Track: the tour of the data is the pair of fans.** No measures. First at a birth A with the caller n: for ALL targets j the branch of the data from the
source to j follows `ray start field (place j)`, scaled by `lenAt`: `P1864.branch_scalar` with `NodesAt.ray` and `DataFits.nodes`; the two charts have a
common automorphism (`P1854.chart_move`, `Cell.scalar`, `DataFits.reads`, `P231.exists_relative`, `P231.reading_eq`) and the same ends. The constants
differ (0 in `ray`, mean * gap in D), but the geometry depends on `shift J (-c)` only: `P1864Det.chord_shift`, `P1864.branch_similar`. Charts agree
on the closed disk only: use trunk points at jumps only, they lie there (`StepFacts.hang`). Then induction on the address with this
for all targets which are left at A: a positive jump or an empty rim gives a birth (`CallersAt.named`, `Child`), a negative jump with targets left goes on
by `NodesAt.fork` with the first of them (`Rim.pass` against `Visit.Stays`, `spot`: lowest heights; `S48.lowest`). Order of the jumps: `StepFacts.sizes`
against `Visit.Cut`; closing point: `StepFacts.hang`; rim, source, targets in lengths: `P1853.Rims`. Roots: `Shape.roots`, `DataFits.root`. Lemma for
`Follows`: composition. -/
def Gap7 : Prop := ∀ (S : Scene) (τ : Tapes) (D : K13.Data), Shape S → NodesAt S τ → CallersAt S τ → DataFits S τ D →
  ∃ V, K13.IsTour D V ∧ ∀ A : Adr, State S τ D A (V (sideAddress A.1 A.2))

/-- **Shows: the tree of the pair shows the visits.** `K13.nodeAt` of `coreTree` is `P661.nodeLim`; compare field by field with `State`: rim, size, sign of the
fan are those of `gift` (induction with `IsWorld.node`, `P660.rim_snoc`), life, area and sides by `Follows` and `P661.limPath`, labels by `State.spot`,
`State.source` against `P661.placeAt` (a birth turns by its mark 0), order by `P661.orderOf`, bit of the roots by `Reading.coin`, below by `upAt`.
`core` and `placed`: `Reading.glued` with `P1637.Fits.cells` and the image of `Φ.view` (= `gift.view`), late descendants fill the cell by
`StepGeometry` and the mesh (`S48.FanMesh`, P913), closure of the open disk under a map which is continuous on the closed disk. Facts for almost
every y: `P661.side_good`, `P660.fan_good`. -/
def Gap8 : Prop := ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z)
  (ζ : Z → Seed) (K : Kernel (Core Z) EmbeddedPart), IsWorld Φ ζ → IsEmbedding Φ K →
    ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (μ : Measure Y) (q : Y → Core Z) (E : Y → EmbeddedPart) (S : Y → Scene),
      IsReading Φ ζ K μ q E S → ∀ᵐ y ∂μ, ∀ D V, DataFits (S y) (tapesOf ζ (q y)) D → K13.IsTour D V →
        (∀ A : Adr, State (S y) (tapesOf ζ (q y)) D A (V (sideAddress A.1 A.2))) →
          let v : K13.Input := (coreTree Φ (q y),E y)
          ∀ a, (∃ p, K13.nodeAt v a = some p ∧ (V a).Shows D.1 a p) ∧
            K13.core v a = closure ((K13.quantum D.1 (V a).caller).embed '' (V a).part) ∧
            K13.frame v.2.1.1.1 '' K13.placed v a = closure ((K13.quantum D.1 (V a).caller).embed '' (V a).part)

/-- **The plan.** -/
theorem exists_plan (g1 : CriticalFK.P1854.Gap1) (g2 : CriticalFK.P1854.Gap2) (g3 : CriticalFK.P1854.Gap3) (g4 : CriticalFK.P1854.Gap4)
    (g5 : CriticalFK.P1854.Gap5) (g6 : CriticalFK.P1854.Gap6) (g7 : CriticalFK.P1854.Gap7) (g8 : CriticalFK.P1854.Gap8) :
    CriticalFK.H18.RealizedExists := by
  obtain ⟨Ω, Z, i1, i2, i3, i4, T, Φ, ζ, w⟩ := g2 g1
  obtain ⟨K, hK, hm, Y, j1, j2, μ, q, E, S, r⟩ := g3 Ω Z T Φ ζ w
  have := hK.markov
  have hN := g4 g1 _ r.isScene
  have hA := g5 _ r.isScene hN
  have hC := g6 g1 _ r.isScene hN hA
  exact ⟨Ω, Z, i1, i2, i3, i4, T, Φ, K, w.tree, w.fan, w.start, hK, hm,
    exploration_of w.fan w.seed r hC hN hA g7 (g8 Ω Z T Φ ζ K w hK Y μ q E S r)⟩

end CriticalFK.P1854
#print axioms CriticalFK.P1854.exists_plan
