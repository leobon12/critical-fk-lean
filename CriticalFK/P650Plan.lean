import CriticalFK.P650Class
import CriticalFK.P650Assemble

/-! P650: **the plan for `S48.StepExists`.** The step is `step w` for a sample `w` of `law` (`P650Defs`). `assemble` (`P650Assemble`) gives the statement
from facts on the sample; eight of them are open and are the gaps below. All else is proved here. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P650
open S44 (levelLaw cutConst)
open S43 (nodeState ActiveNode)

/-- Almost surely every piece is a part of the disk, with its chart `cht w n` and its disk `dsk w n`. -/
def FitsAE : Prop := ∀ᵐ w ∂law, ∀ n c, pc w n = some c → Fits w n c

/-- Fields and charts of the pieces are measurable up to null sets. -/
def ChartsMeas : Prop := (∀ n, AEMeasurable (fun w => fld w n) law) ∧
  ∀ (n : ℕ) (z : S07.ClosedDisk), AEMeasurable (fun w => (step w).shut n z) law

/-- A dense sequence of the closed disk. -/
def dpt : ℕ → S07.ClosedDisk := @TopologicalSpace.denseSeq S07.ClosedDisk _ _ ⟨⟨0, by simp⟩⟩

/-- What is known before the fields of the pieces: path, disks, charts (by their values on a dense sequence). -/
def past (w : Smp) : (S07.CornerPath × (ℕ → S05.D)) × (ℕ → ℕ → ℂ) := ((path w, dsk w), fun n i => (step w).shut n (dpt i))

/-- The fields of the pieces are independent free fields, given path, disks and charts. -/
def FreshAll : Prop := law.map (fun w => (past w, fld w)) = (law.map past).prod (Measure.infinitePi fun _ : ℕ => levelLaw 0)

/-- **The nested loops of a piece are the nested loops of the field in the piece**: the vertices of the nesting tree of the restricted field in the
image window `P475.wimg (cht w n)`, with the constant `cutConst 0 c`, are the images of the loops of `nst (fld w n)`: window = image of the inside,
boundary of the window = image of the trace. -/
def Nests (w : Smp) : Prop := ∀ n c, pc w n = some c →
  ∃ e : {s : List ℕ // s ≠ [] ∧ ActiveNode (P475.wimg (cht w n)) (cutConst 0 c) (restrictField (P475.wimg (cht w n)) w.1.2.2) s} ≃
      ST3.Occurrence (nst (fld w n)),
    ∀ s, points (nodeState (P475.wimg (cht w n)) (cutConst 0 c) (restrictField (P475.wimg (cht w n)) w.1.2.2) s.1).1 =
        cht w n '' {z : ℂ | OnePoint.some z ∈ ST3.loopInterior (ST3.occurrenceLoop (e s))} ∧
      frontier (points (nodeState (P475.wimg (cht w n)) (cutConst 0 c) (restrictField (P475.wimg (cht w n)) w.1.2.2) s.1).1) =
        cht w n '' {z : ℂ | OnePoint.some z ∈ (ST3.occurrenceLoop (e s)).trace}

/-- **Classes of the pieces.** Path and classes `rt w n` are AE-measurable, and given the path the classes are independent, each the class of a critical
disk of length 1. Idea: `smp_law` (P650Law) says that `smp` has the law `(P475.mkd (S05.K 2 1)).prod critLaw`, so `P475.Nd (dirac 1) law br` holds
(`Sim` for μ = K 2 1; `Measure.dirac_bind P475.meas_K`); then `P475.Nd.path`, `Nd.path_law`, `Nd.full` (P475Laws, P475LawsPast) give the path, its law and
`S07.FullMarkedLaw`. Rectangles: for finitely many labels, split over the set of used labels (`P475.lbl`, `lpick`, `lpick_some`, `chv_eq` in P475Kids),
apply `FullMarkedLaw` to the root-invariant tests `d ↦ 1 (P107.root 2 (scaleDisk (per d ^ 2)⁻¹ d) ∈ t)`; `S05.K 2 s` scaled by its length is `S05.K 2 1`
(`P494.disk_scale`, P494Scale; `P467.root_resc`), unused labels use the spare disks `(w.2 n).1`. A tuple of classes: `P107.measurable_root`,
`P107.root_equiv`; `Measure.eq_infinitePi`, `Measure.prod_eq`. Named statements for `P475.Inp`: CritMap_exists, TourUnique, Q13_fresh, P5_3, Q17_return,
and Q17_clock; the other fields of `Inp` have proofs without hypotheses (P201, P460, P463); `LengthReadoutTwo` from `P475.lengthReadout_two_of`. -/
def Gap1 : Prop := Roots

/-- **Pieces are parts of the disk.** For almost every sample `Fits w n c` (P650Split) for all pieces. Idea: `ae_always` (P650Law) with
`P475.always_kd` (P475Each: `Kd.conf`, `Kd.cht`, `Kd.img`; `P475.kid_img` for the labelled boundary, `kid_raw`) for the chart `c.chart` and the disk
`c.disk`; `class_ae` (P650Class) says that `unit c` and `dsk w n` have the same class, so `P157.mv (unit c, dsk w n)` is an automorphism with `mv_field`,
`mv_onto`, `mv_cont`, `mv_closed`, `mv_circle` (P157Couple), which takes the root and the length measure of `dsk w n` to those of `unit c`. Scaling:
`P494.scaleDisk_eq`, `scale_back`, `label_scale`, `area_scale` (P494Scale), `P475.child_per`. Area: `P158.cuts_of` (P158Cuts, with `P158.K_fine`) and the
change of the area under `mv`. The perimeter is positive by `P475.ae_OK` for the children (`MatchedJumps`, `P475.size_pos`). -/
def Gap2 : Prop := Roots → FitsAE

/-- **Measurability of charts and fields.** `fld w n` and the values `(step w).shut n z`, z in the closed disk, are AE-measurable. Idea: `P475.exists_data`
(P475Kid) gives for the cut number m Borel versions of existence, chart `C` and field `T` on the samples `smp`; the number m of the jump label n is
`S07.cutIndex (br w) n` (split over its countably many values; `P156.measurable_code`, `P475.child_iff`); `P157.measurable_mv` with `dsk_meas`
(P650Class) for the automorphism; pullback of a field in a measurable random chart: `P475.meas_pull` (P475Cells), `pullAdd` of a composition;
in the open disk `shutOf (cht w n)` is `cht w n` because of `Fits.cont`; on the circle the value is the limit of the values at `(1-1/k) z`. -/
def Gap3 : Prop := Roots → FitsAE → ChartsMeas

/-- **Fresh fields.** Given path, disks and charts (`past`), the fields `fld w n` are independent zero-boundary free fields. Idea: joint version of
`P475.kid_rect`/`past_law` (P475Fresh) for finitely many pieces with distinct cuts: `S44.Q13_fresh` gives, for fixed marks and given geometry, independent
free fields in the charts of finitely many cuts; path, classes, charts `c.chart` and constants are functions of (disk, target, geometry) = `smp w`, and
`dsk w n` uses in addition only the variables `(w.2 n).1`, `(w.2 n).2.1`, which are independent of everything else. Then the automorphism
`P157.mv (unit c, dsk w n)` is fixed given these data, and the free field in the disk is invariant under it (`P475.image_law`, P475Cells;
`gff_map_distPullback_const`). Unused labels have the spare fields `(w.2 n).2.2`. Split over the cut numbers of the labels, rectangles, `Measure.prod_eq`,
`Measure.eq_infinitePi`. -/
def Gap4 : Prop := Roots → FitsAE → ChartsMeas → FreshAll

/-- **Change of the proxy metric.** For almost every sample and every piece the lengths of the proxy metric of the disk along images of paths are the
weighted lengths for the scaled disk of the piece. Idea: as `P157.move_ae` (P157Swap) and clause 1 of `P155` (P155Main): `P146.proxy_pullback` (P146Proxy) with
E a point, P = `law`, U = V = `dWin`, h = `S05.unitField 2 (w.1.1).1`, f n = id, a n = `cht w n` for a piece and id otherwise, g n = field of the scaled
disk `S08.scaleDisk (c.perimeter ^ 2) (dsk w n).1` for a piece and h otherwise (Borel versions from `ChartsMeas`). Locally free: `dsk w n` has the law
`S05.K 2 1` and is independent of the path (`disks_of`, P650Class), the scale is a function of the path; mixtures and restrictions of the measure as in P155.
The equation for g is `Fits.unit`/`Fits.cut` (P650Split). -/
def Gap5 : Prop := Roots → FitsAE → ChartsMeas →
  ∀ᵐ w ∂law, ∀ n c, pc w n = some c → S07.ProxyChange w.1.1.1 (S08.scaleDisk (c.perimeter ^ 2) (dsk w n).1) (cht w n)

/-- **Place of the pieces** (`Placed`, P650Geometry): the pieces are disjoint, no traced boundary point lies in a piece, finitely many pieces have diameter
at least ε, the pieces have full area. Idea: `cht w n '' ball = c.chart '' ball` (`P157.mv_onto`); disjoint: `Cuts.2` from `P158.cuts_of` (P158Cuts), or
`Kd` and distinct cut numbers for distinct labels; boundary points: the occurrence images lie on the trunk or on boundaries of pieces
(P158Glue, P158Nodes); full area: `P158.full_ae` (P158Null) and `P158.rest_null` (P158Exact), or `S07.L5_8d` for the first generation; finitely many large pieces:
`S07.L5_8c` (or `P157.L5_8c_canonical_of_nodes`, P157Main) for the first generation of the recursion, whose root is the branch `br w`
(law of the root: `S07.recursiveInputLaw 1 0`; the claim depends on the branch only). -/
def Gap6 : Prop := Roots → FitsAE → ∀ᵐ w ∂law, Placed w

/-- **Nested loops in the random chart of a piece** (`Nests`). Idea: (a) for a FIXED conformal map f from `dWin` onto the window `P475.wimg f` and a
free field with constant b on it, all vertices of the nesting tree are compatible with f: `P38.ae_all_node_properties` with the property
`P38.ConformalCompatible` (`P38.measurable_conformalCompatible`), its one-window case from `P465.img_two` (P465Push) as in `P475.fixed_good`, then
`P38.conformal_tree_states` (P38ConformalTree) gives the bijection of the trees. (b) The set of pairs (chart, field) where this holds is measurable: as
`P475.meas_goodC`, node by node. (c) The chart is independent of `fld w n` by `FreshAll`, so Fubini as in `P475.random_good` (P475Cells). (d) The
constant `cutConst 0 c`: `P475.ae_shift` (P475Couple; countably many constants, 0 and ± the gap). (e) For `dWin` and constant 0: `nst_spec` (P650Exist)
gives the readout; insides are the windows by `P157.nested_inside`, `P38.ae_childClosureInside`; images of closures by `P475.image_closure`,
`P475.image_frontier`. -/
def Gap7 : Prop := Roots → FitsAE → ChartsMeas → FreshAll → ∀ᵐ w ∂law, Nests w

/-- **The loops of the disk** (`Loops`, P650Split) are the boundaries of the positive pieces and the images of the loops of the pieces. Idea, on one sample: the
loops of `nst w.1.2.2` are the vertices ≠ [] of the nesting tree of `w.1.2.2` in `dWin` with constant 0 (`nst_spec`). `Kd` from `P475.always_kd`
(P475Each) and `ae_always`: every cell of the first layer lies in a piece (`Kd.all`); a positive piece is a cell with its constant (`Kd.pos`), so its
nesting tree is the subtree at this cell; for a negative piece the layer in the piece consists of the cells inside with the same labels (`Kd.neg`,
constant `cutConst 0 c = 0`), so the subtrees at these cells agree, because a subtree depends only on window, label and field (compare `P475.inv_pos`,
`inv_neg`, `neg_cells`, `survive`, `loop_trace` in P475Loops, P475Survive). With `Nests` and `Fits` translate windows and boundaries; the inside of a loop is its
window as in the proof of `P157.nested_inside` (P157Inside), see also `P39.inside_eq_loopInterior`; boundary of a positive piece: `Kd.img`. -/
def Gap8 : Prop := Roots → FitsAE → (∀ᵐ w ∂law, Nests w) → ∀ᵐ w ∂law, Loops w

theorem past_meas (h : Roots) (hC : ChartsMeas) : AEMeasurable past law :=
  (h.1.prodMk (AEMeasurable.of_eval (dsk_meas h))).prodMk (AEMeasurable.of_eval fun n => AEMeasurable.of_eval fun i => hC.2 n (dpt i))

theorem fresh_of (h : Roots) (hC : ChartsMeas) (hf : FreshAll) : Fresh := by
  have aP := past_meas h hC
  have aF : AEMeasurable fld law := AEMeasurable.of_eval hC.1
  have pX : IsProbabilityMeasure (law.map past) := (Measure.isProbabilityMeasure_map_iff aP).2 inferInstance
  have e1 : law.map (fun w => (path w, dsk w)) = (law.map past).map Prod.fst :=
    (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable aP).symm
  have q : MeasurePreserving (fun z : ((S07.CornerPath × (ℕ → S05.D)) × (ℕ → ℕ → ℂ)) × (ℕ → Fld dWin) => (z.1.1, z.2))
      ((law.map past).prod (Measure.infinitePi fun _ : ℕ => levelLaw 0))
      (((law.map past).map Prod.fst).prod (Measure.infinitePi fun _ : ℕ => levelLaw 0)) := by
    have : IsProbabilityMeasure ((law.map past).map Prod.fst) := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 pX
    exact (measurable_fst.measurePreserving (law.map past)).prod (MeasurePreserving.id _)
  have e := q.map_eq
  rw [← hf, AEMeasurable.map_map_of_aemeasurable q.measurable.aemeasurable (aP.prodMk aF)] at e
  unfold Fresh
  rw [e1]; exact e

/-- **`S48.StepExists`** from the eight gaps and named statements of S44. -/
theorem StepExists_plan (g1 : CriticalFK.P650.Gap1) (g2 : CriticalFK.P650.Gap2) (g3 : CriticalFK.P650.Gap3) (g4 : CriticalFK.P650.Gap4)
    (g5 : CriticalFK.P650.Gap5) (g6 : CriticalFK.P650.Gap6) (g7 : CriticalFK.P650.Gap7) (g8 : CriticalFK.P650.Gap8)
    (h1 : CriticalFK.S44.P5_3) (h2 : CriticalFK.S44.P5_3_mixed) (h3 : CriticalFK.S09.LabelInput_critical) (h4 : CriticalFK.S44.Q16_source) :
    CriticalFK.S48.StepExists := by
  have r : Roots := g1
  have f : FitsAE := g2 r
  have m : ChartsMeas := g3 r f
  have a : FreshAll := g4 r f m
  exact assemble h1 h2 h3 h4 ⟨r.1, dsk_meas r, m.1, m.2⟩ (disks_of r) (fresh_of r m a) f (g5 r f m) (g6 r f) (g8 r f (g7 r f m a))

end CriticalFK.P650
