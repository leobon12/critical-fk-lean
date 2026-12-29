import CriticalFK.P1621Assembly

/-! PLAN for `P1621.PairReaders`: Borel readers for two given surfaces. This is what the plan of P701 uses of `P701.Gap2`
(`P1621Use.lean`: `L7_26_of_pairs`, `U8_2_conversion_of_pairs`). The present text of `P701.Gap2` is NOT derived: it also asks for one law of
the tree for all surfaces, which `IsSurface` does not give.

All pieces: a surface x and a surface y, both of random size or both of exact sizes (`Alike`; the mixed case is proved, `both_mixed`), are
given FIRST. Then one Borel function of the view (marked sphere, height, tree, chart marks) is asked for. So null sets of the two laws may be
thrown away, and for each surface alone a function is a corollary (take y = x). What must be shown is that the reading is a limit which does not
see the sizes: two sequences of finite maps with the same limits give the same value. -/
noncomputable section
namespace CriticalFK.P1621

/-- The axes of the limit cut (first coordinates, durations, paths of the sweeps). Idea: they are limits of the finite axes along the sample.
First coordinates: `P1311.coordinate_limit`, `sweep_limit`, `ring_limit`, `chunk_limit`, `birth_limit`. Durations: `P1160.end_of`. Paths: the
piece of the path of the node between two times which are no jumps (`P1374.follow`, `P1374.Base`). `P599.Cut.cut_eq` and its proof turn the
limit along the sample into `L.cut`. The value is a formula in tree and marks: put the maps of x and y alternately into one sequence with
the same tree (`P1159.seqData`, `SeqBase_of`) to see it. A Borel function: `P560.inverse_of_injOn`. -/
def Gap1 : Prop := PairAxes

/-- Tree and axes give the rest of the cut. `pairRest_of` is to be used after that. Its proof uses only the names. -/
def Gap2 : Prop := PairRest

/-- Whether a chart is stable. For ONE surface it settles: `P551.ChartCodeStabilizes_of`. New: the decision is the same for x and y with the
same tree and marks. Idea: the proofs of that theorem use of the extraction only `P964.Ext`, seeds inside (0,1) and `P1644.NodeTyp`; the sphere
does not occur (`P1513`, `P1514`, `P964`, `P1644` to `P1649`, `P1674` to `P1681`). So state them for a coupling of x and y with one tree, whose
maps stand alternately in one sequence. WARNING: `Conv.source` also asks for the limit of the unused seed of a caller which is not fresh;
the tree does not contain it, so couple these seeds too. Couple the LAWS of (maps, tree, marks), which live on standard Borel spaces; Ω and Ω'
are arbitrary. -/
def Gap3 : Prop := PairEvents

/-- Places of the callers below the entries of a block, in the chart `marks`. Idea: as `P599.Gap4`, the limit cell at address a is the
intersection over n of the closures of the unions of the descendants with number at least n. The given limit cells may be larger and are not
part of the view. This set is the closure of the loops of the sphere inside it; a loop is found in the tree by the area of its filling. Use
`SpatialComparison`, `PrimaryCellsFill`, S12.L7_2_mesh_exact, S09.P5_18, S08.P5_9. -/
def Gap4 : Prop := PairCells

/-- Places of the parts of the pieces between two rational fractions. Idea: `P599.Gap5` with the cells read as in Gap4. WARNING as
there: the inner end points of a ring part converge in probability only; use `HasMosaicLimits` for slices between marks. -/
def Gap5 : Prop := PairParts

/-- Places of the flags which a block does not cover. Idea: `P599.Gap6`: the limit is the union of the limits of the sweeps and terminals outside
of the block, with the cells read as in Gap4. Use `SpatialComparison`, `HasMosaicLimits` (stars). -/
def Gap6 : Prop := PairOutside

/-- Places of a piece of the chart with its star. Idea: as Gap5 with the fractions
0 and 1, but for every piece of the chart, also for those which belong to no block; the star adds only flags which touch the cell, and edges are
short in the limit. Use the lemmas of P1823, `HasMosaicLimits` (cells and stars), `SpatialComparison`. -/
def Gap7 : Prop := PairPieces

theorem PairReaders_plan (hC : CriticalFK.S02.CLE4SphereLaw) (g1 : CriticalFK.P1621.Gap1) (g2 : CriticalFK.P1621.Gap2)
    (g3 : CriticalFK.P1621.Gap3) (g4 : CriticalFK.P1621.Gap4) (g5 : CriticalFK.P1621.Gap5) (g6 : CriticalFK.P1621.Gap6)
    (g7 : CriticalFK.P1621.Gap7) :
    CriticalFK.P1621.PairReaders :=
  pairReaders_of hC g1 g2 g3 g4 g5 g6 g7

end CriticalFK.P1621
