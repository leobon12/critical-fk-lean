import CriticalFK.P598Glue

/-! PLAN for `I01.P7_23_actual` (Proposition 7.23, pp.128--134). Proved here and in the files P598*: finitely many
classes of block laws among independent copies give the chart choice (`chart_choice`), and the assembly. Open: the
eight gaps below. In all of them "given the local data" means: given both fields on U and the pool. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P598
open I01

/-- Φ holds for every extraction of maps of random size in the chart `marks`. In the chart `sphere` the frame may look at the
sources of the tree, and then `IsRealization` is false. -/
def ForSurfaces (Φ : (Ω : Type) → (_ : MeasurableSpace Ω) → RawSurfaceData Ω → BlockLimits Ω → ReadChart → Prop) :
    Prop :=
  ∀ (Ω : Type) (m : MeasurableSpace Ω) (x : RawSurfaceData Ω) (T : CostUnits) (F : LocalReaders)
    (L : BlockLimits Ω), IsSurfaceBlocks .free x T F L → Φ Ω m x L .marks

/-- Given fields and a knowing pool, the inputs fall into finitely many classes for the relation R in W. -/
def FiniteClasses (R : ReadChart → Set ℂ → Set (SurfaceInput × SurfaceInput)) : Prop :=
  ForSurfaces fun _ _ x _ g => ∀ q, IsRealization g (x.primary.law.map (surfaceInput x)) q →
    ∀ U : Window, LeavesRoom U → ∀ κ, IsJointPools g x q seedsLaw κ → Knows g x q U κ →
    ∀ W : Window, Inside W U → ∀ [IsFiniteMeasure (fieldInputLaw g x ⊗ₘ averaged q κ)],
      FinitelyMany (fieldInputLaw g x ⊗ₘ averaged q κ) (localOf g U) (onField (SameClass (R g (points W))))

/-- Numbers of local types. For given kinds of pieces and given local rows the lattice, the columns and the constant
of a block of a typical chart are bounded, so there are finitely many types `SameLocal`, and `localNumber` (a least
code) takes finitely many values. Idea: `I01.L7_12` for the library `chartProjections` with the buffers of
`retentionGroups`; kindCode fixes dim, number of local chunks (rows `outer`) and pieces, so `complexity`; equal
`typeAt`, rows and layout give equal `chartReferenceRecipe` (its type has only local lengths). Take care that L7_12
speaks of retained groupings: first show that lattice and residue depend on the code only (`compiledRow_unique`). -/
def Gap1 : Prop := ForSurfaces fun _ _ x _ _ => NumbersBounded x

/-- Existence. Almost every sample has a set of positive mass of (chart, block, marks) which works for K, leaves a
reservoir, and whose pieces and entries stay in W. Idea: take the buffers K inside W in `I01.L7_6_retention_actual`
and `L7_6_reservoir_actual`; `ExplorationMesh` makes the pieces small, so those which meet K stay in W;
`FiniteChartCompilation` and `I01.L7_11` give Compilable, SplitImage, free first rows and absorbed columns, which is
`Separable`; finite events which hold for all large sizes give the stable event. Fubini over the marks. The set need
not be measurable (outer measure). -/
def Gap2 : Prop := ForSurfaces fun _ _ x _ g => ∀ (K : Set ℂ) (W : Window), IsCompact K → K ⊆ points W →
  IsCompact (closure (points W)) → ∀ᵐ ω ∂x.primary.law,
    ((Measure.count : Measure LocalChartType).prod mosaicMarkLaw) {e | Good g x K (points W) e.1 (ω,e.2)} ≠ 0

/-- Alike inputs have equivalent block laws. On a conull set S of inputs: if v and v' have the same fields on U and
the same rings, passages and ends in W, every block of v in W is a block of v' with the same data, and null sets of
marks go to null sets. Idea: pieces of a block are ring parts, parts of passages, bridges at jumps, and ends; match them
one by one. Lengths of common arcs are lengths of h on the same arcs, so rows and offsets agree (S09.C5_13: finitely
many labels at a point; no atoms, S14.PositiveJumpClock and S14.P7_23d for the times). Complete the block to a chart
of v' by Gap2's argument. Limits are read as in P591Plan (Gap1 to Gap6 there). -/
def Gap3 : Prop := ForSurfaces fun _ _ x L g => ∀ (K : Set ℂ) (U W : Window), IsCompact K → K ⊆ points W →
  Inside W U → ∀ G f, IsReading g x L K (points W) G f → ∃ S : Set FieldInput,
    (∀ᵐ v ∂fieldInputLaw g x, v ∈ S) ∧ ∀ v ∈ S, ∀ v' ∈ S, Alike g U (points W) v v' →
      (v,v') ∈ below (fieldChartKernel G f).fst

/-- Realization. The tree of one surface with its places is the exploration of Section 6 in a SIGNED field J', in the
real field h, from the root ring, with fresh sources and target lists. J' has the loops of J and the directions of the
tree; it is not J. Idea: J' is built from the loops, the directions of the positive callers
and an even base level, its law given state and loops is that of the companion because the directions are fair coins;
charts by S04, S05; branches by S07.P5_3, P5_7a (`S44.P5_7a`), S08.P5_11; joint limits by S09.P5_18, `SpatialComparison`,
`PrimaryLabels`; sources by S12.D7_1. The two unknown units b, c and the two orientation bits are existential. -/
def Gap4 : Prop := ForSurfaces fun _ _ x _ g => ∃ q, IsRealization g (x.primary.law.map (surfaceInput x)) q

/-- Pools. For every realization there are private pools for all patches, independent of each other and of both fields
on the plane, which leave finitely many classes of the exploration in each patch. Idea: patch i holds, in an order read
from the loops of the fields on U_i, the directions of the loops, one source and one target list for every inner caller,
one sample for every local boundary category (S14.SourcePoolMarginals, S11.U6_sourcePools_geometric, S11.P6_14), and
one exponential clock for every loop, so that the root ring is the loop with the least clock over weight: at most one
candidate lies in U_i. Draw the pool from input and exploration by the reverse conditional law. S11 gives a coupling
Q only; use its proof (P227), and keep the ORDER of the targets. J' on O has finitely many values given J on U and the
directions (S10.P6_1_local). -/
def Gap5 : Prop := ForSurfaces fun _ _ x _ g => ∀ q, IsRealization g (x.primary.law.map (surfaceInput x)) q →
  ∀ (n : ℕ) (K : Fin n → Set ℂ) (U : Fin n → Window), IsPatches K U →
    ∃ κ : Kernel (FieldInput × Slice) (Fin n → Seeds),
      IsJointPools g x q (Measure.pi fun _ => seedsLaw) κ ∧ ∀ i, Knows g x q (U i) (κ.map fun p => p i)

/-- Rings. Finitely many classes of positive callers near W. Idea: in one class of `Knows` the signed field agrees on O.
The positive callers are the sides of the loops which do not contain the root ring. A loop inside O which does not
surround the ring in one copy has the same inner side in every copy; only finitely many loops cross O near W, and
each has two sides and two directions. If the root ring lies in O it is the same in the class. Use
S10.P6_1_local, S11.P6_11, local finiteness of large loops. -/
def Gap6 : Prop := FiniteClasses Rings

/-- Passages. Finitely many classes of passages in W. Idea: in one class of `Knows` inner callers agree completely. A
caller which crosses O has finitely many crossings near W; each is determined by its pattern, its first local target or
a finite exterior prefix, and its entrance (S11.P6_14, C6_15, their ordered versions `P6_14_order`,
`P6_14_refinement`). Equal route in W and equal fields give equal elapsed times and increments (S10.L6_5 and the clock
readouts), and the child at a time is read from the route. If the root ring lies in O, cut out a small ball inside
its inner disk first; then the ring separates two points outside the window, as S11 needs. S11 speaks of the law of
the free field: pass to the weighted law through the conditional support (S11.U6_localVersions_atoms), not through
infinite products. Section 6 for one infinite array of copies: `gather`. -/
def Gap7 : Prop := FiniteClasses Passages

/-- Ends. Finitely many classes of remaining cells inside W. Idea: such a cell lies in one inner caller, which is the
same in a class of `Knows`, or in a crossing caller after one of finitely many entrances; then the rest of the route is
determined by the local targets in their order (S11.C6_15). The remaining labels are read from the running minima of the
two sides, `Realizes` identifies them with the targets of the exploration; both sides are lengths of the boundary
of the remaining cell. Trees below equal cells with equal sources and targets are equal, by recursion over
addresses. The base point of a fresh source is where the parent route closed the loop. -/
def Gap8 : Prop := FiniteClasses Ends

theorem P7_23_actual_plan (h1 : I01.ChartsFromInput) (h2 : I01.FieldInputMeasurable) (g1 : Gap1) (g2 : Gap2)
    (g3 : Gap3) (g4 : Gap4) (g5 : Gap5) (g6 : Gap6) (g7 : Gap7) (g8 : Gap8) : I01.P7_23_actual := by
  intro Ω _ x T F L hb _ n K U hP
  have hg : ReadChart.marks ≠ .finite := by decide
  obtain ⟨p1,p2,p3,p4,p5⟩ := h2 .free Ω x hb.1 .marks hg
  have i1 : IsProbabilityMeasure x.primary.law := by
    rw [← p2]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 p1
  have i2 : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 p1
  obtain ⟨q,hq⟩ := g4 Ω _ x T F L hb
  have i3 := hq.1
  obtain ⟨κ,hκ,hK⟩ := g5 Ω _ x T F L hb q hq n K U hP
  have i4 := hκ.1
  refine ⟨averaged q κ,averaged_pools q κ hκ,fun i => ?_⟩
  have i5 := (p5 (U i)).1
  let κ' : Kernel (FieldInput × Slice) Seeds := κ.map fun p => p i
  have i6 : IsMarkovKernel κ' := Kernel.IsMarkovKernel.map κ (measurable_pi_apply i)
  have hj : IsJointPools .marks x q seedsLaw κ' := joint_patch q κ hκ i
  obtain ⟨hKc,hKU,hroom⟩ := hP.1 i
  obtain ⟨W₀,hW₀,hKW,hWU,hWc⟩ := exists_open_between_and_isCompact_closure hKc (U i).isOpen hKU
  let W : Window := ⟨W₀,hW₀⟩
  have hin : Inside W (U i) := ⟨hWc,hWU⟩
  obtain ⟨G,f,hr⟩ := reading_exists h1 hb hg hKc (points W)
  obtain ⟨S,hS,hS'⟩ := g3 Ω _ x T F L hb (K i) (U i) W hKc hKW hin G f hr
  rw [averaged_patch]
  refine chart_choice p2 p3 (averaged q κ') (g1 Ω _ x T F L hb) hr
    (kernel_ne_zero p2 p3 hr (g2 Ω _ x T F L hb (K i) W hKc hKW hWc)) ?_
  exact finitelyMany_blocks (averaged q κ') hS hS'
    (g6 Ω _ x T F L hb q hq (U i) hroom κ' hj (hK i) W hin)
    (g7 Ω _ x T F L hb q hq (U i) hroom κ' hj (hK i) W hin)
    (g8 Ω _ x T F L hb q hq (U i) hroom κ' hj (hK i) W hin)

end CriticalFK.P598
#print axioms CriticalFK.P598.P7_23_actual_plan
