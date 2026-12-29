import CriticalFK.P557Record
import CriticalFK.P557Advance
import CriticalFK.P1599Glue

/-! P557, plan. `I01.RawRecordExtraction_repaired` (p. 145) from Gap1 and Gap2; U8.5-advance (p. 146),
`I01.U8_5_advance_actual`, from Gap3 to Gap7 and the named step `I01.FieldInputMeasurable`. -/
noncomputable section
namespace CriticalFK.P557

/-- One coupling for each size (p. 145, choice before the quantiles). For a raw extraction x choose L P for every
size P ≥ 1: law of the chart of stage 0 of a raw extraction of size P; crossing lengths bounded below in probability
for P in compact sets (take the coupling piecewise constant or continuous in P); all stages, those of x and those
of L, can be put over ONE input with the limit law of x: glue conditionally independently given the full input
(this keeps IsNeutralEmbedding), then a diagonal subsequence. Convergence of the lengths is NOT asked here.
Files: P538RawStages, P515 (measurability of the ring), P345Quantile, statements RawSurfaceExtractionExists,
SurfaceFamilyExists. NOT A TASK ANY MORE: `Gap1_of_sizes` below proves it from
`P1599.Gap4`, `P1599.Gap5`, `P1599.Gap6`. -/
def Gap1 : Prop := CouplingFamily

/-- Countably many raw extractions over one input, any positive units: after a subsequence there is a family over
one input with the same sizes and the same law of the chart at each stage, whose costs converge in all three charts.
Idea: let stage j come from a near copy (T',E') of the input (T,E): T' depends only on the cell of T in a finite
partition of level m_j, m_j → ∞ slowly, E' has law q(T') and is coupled close to E; so the conditional laws of the
costs given the input converge, and IsNeutralEmbedding stays. Then Skorokhod given the input. The joint law with the
limit is not kept, on purpose (P538FixedEnvironment); the law of the input is kept (`P1599.inputLaw_of_read`). Charts `sphere` and `finite` are direct. OPEN POINT: in the
chart `marks` the tests move with the input, so convergence for almost every gauge needs its own argument. Files:
P538*, S12 compactness of observation arrays. -/
def Gap2 : Prop := FamilyRecoupling

/-- P8.1 (p. 139) for bad events which only have the product bound given the fields, constants q₀ β a M first.
Idea: proof of P8.1 with conditional Borel-Cantelli given F: one label for each ring by residue classes, finitely many
patches, union over selections of disjoint rings, product bound with B, mean of B at most q₀ under the prototype pair,
transferred by absolute continuity on mark-free windows. Lemmas: P348 (`trial_unif`, `ref`, `sel_overlap`,
`exists_patch`, `to_one`), S15 grid shells. Definitions: P557Kernels. -/
def Gap3 : Prop := AlignedRings

/-- T7.24 (pp. 134-135) for the prototype ring and all mark-free shells with ONE list, chosen before the shells, in the
chart `marks`. NOT A TASK ANY MORE: `P1602Plan` proves it from its own gaps. The pool of a
shell must be the MOVED pool of the prototype; T7.24 for n patches cannot be used as a black box. -/
def Gap4 : Prop := ShellCatalogue

/-- L7.20, products (pp. 127-128) for disjoint RINGS: given the full input the readings of disjoint mark-free rings
are independent. I01.L7_20_product_actual covers only disjoint protected balls, and rings can surround each other.
Idea: cut the prototype at the cells which meet the rings; the pieces are conditionally independent given tree and
sphere; the reading of a ring depends only on cells near it. -/
def Gap5 : Prop := ShellProducts

/-- U8.2-localclass for the fields of the actual maps (pp. 138-139): the local field law at the prototype ring has all
null sets of the prototype pair, and on every mark-free window it is absolutely continuous to it. Lemmas:
P342.U8_2_localclass_of, S09.P5_18 (law of the marked sphere), S10.P6_1 (auxiliary field), IsRawSurfaceExtraction
(the law of sphere and height is equivalent to pairContinuumClass). -/
def Gap6 : Prop := SurfaceLocalClass

/-- One conditional law for both frames (pp. 124-125; K35). The quantiles of p. 145 are read in the chart `sphere`, the shells
in the chart `marks`. The law of all profiles given tree and embedding is ONE function of what the input shows in the chart
(`I01.viewOf`: state, loops, coloured central loop, height, tree, places of all cells). Idea: given the tree the finite
maps without their three marks do not depend on the embedding (`IsNeutralEmbedding`); a profile is a limit of readings of
walks and curves which pass through finite cells, and these lie near the limit cells, whose places in the chart are in the
view (`SpatialComparison`, `ExplorationMesh`, `PrimaryCellsFill`); so the profile is one Borel functional of (finite maps, view),
for both charts, up to null sets; `EvenRed` says that, on the event "third mark red", the null sets are the same. Strict and regularized readings agree by monotone buffers.
Files: I01DefsSurface, P538NeutralContract, P589Surface, S12.L7_2_mesh_exact, `P1599.LimitCells` (limits of finite cells). -/
def Gap7 : Prop := FrameKernels

theorem Gap1_of_sizes (h4 : P1599.AllSizes) (h5 : P1599.StandardCopy) (h6 : P1599.PrefixChange) :
    CriticalFK.P557.Gap1 := P1599.couplingFamily_of h4 h5 h6

theorem recordArrayExists_plan (h1 : Gap1) (h2 : Gap2) : RecordArrayExists := recordArray_of h1 h2

theorem RawRecordExtraction_repaired_plan (h1 : CriticalFK.P557.Gap1) (h2 : CriticalFK.P557.Gap2) :
    CriticalFK.I01.RawRecordExtraction_repaired := recordExtraction_of_array (recordArray_of h1 h2)

theorem U8_5_advance_actual_plan (hF : CriticalFK.I01.FieldInputMeasurable) (h9 : CriticalFK.S08.P5_9) (h3 : CriticalFK.P557.Gap3)
    (h4 : CriticalFK.P557.Gap4) (h5 : CriticalFK.P557.Gap5) (h6 : CriticalFK.P557.Gap6)
    (h7 : CriticalFK.P557.Gap7) : CriticalFK.I01.U8_5_advance_actual := advance_of_statements hF h9 h3 h4 h5 h6 h7

end CriticalFK.P557

#print axioms CriticalFK.P557.RawRecordExtraction_repaired_plan
#print axioms CriticalFK.P557.U8_5_advance_actual_plan
