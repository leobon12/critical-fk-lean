import CriticalFK.P615Round
import CriticalFK.P615Law
import CriticalFK.P615Deep
import CriticalFK.P615Good
import CriticalFK.S01StatementsLocalLaws
import CriticalFK.S01StatementsLimit

/-! P615, plan for `S49.E2_first`, `S49.E2_deep`. Proved: the law of the cut from a measurable reader, the contraction (the error of "the inside is
free" is at most `1-q` times itself), the passage from depth `n` to `n+1`. The gaps are independent; words: `P615PlanDefs`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P615
open S49 ST3

/-- **A measurable reader of the cut of depth `n`.** Measure theory and charts; `HoleAll` gives the cuts, `E2_count` the loop
(`counting = dirac`, so the loop is a measurable function of the collection). The chart: the set of (loop, root, chart in `C(closed disk, ℂ)`) is Borel
(`P615MapSets`: `measurableSet_on`, `_in`, `_inj`, `isClosed_hol`), its sections are single points (`P612.inner_chart_unique`; for the outside
`P615.exists_outer`, `P615.chart_unique`), so the chart is a measurable function (`P615.graph_measurable`, P615ChartMeas). Then the readouts: fields by
testing against countably many test functions, loops by `P170.measurableSet_trace`, length labels by `P601.measurable_circleLen`. Root:
a Borel choice of a point of the trace. `good`: a Borel subset of full measure for every `l`; take it for `l = 1` and carry it by constants (`P616` has a similar piece, `P938*.lean`. -/
def Gap1 : Prop := HoleAll → E2_count → ∀ n, Nonempty (CutReader n)

/-- **The laws of one round** (`RoundLaw`). `outer`: `P607.E2_marks_of` and `Reads.law` (loops independent of the field in the chart of every mark), then all
product tests determine the law (s-finite). `P888Lengths` (`P888.whole`, `P888.lengths`) has `whole` and `len`; `P888Plan` cuts `mview`, `outer` and the law of one cell
into tasks: use their theorems, new here is only that `cells` is joint with `dat`, and `mdat`, the map `k`. `cells`: `P610.marked_cell_integral`, `P610.End` (`ci`: the cell given all other data, also the lengths of the
whole surface, `eroot`), with `P607.J_split`, `P607.root_integral_disc`, `P607.normalized_prescribed` for the mean over one cell: its marked law is exactly
`coreLaw (a+b)` because the mass `(a+b)⁻²` cancels. `whole`: `P430.D2_int`. `mcell`: `P610.free_measurable`, `P610.cellMap` (measurable, joint);
at the root 1 the limit along `i/n`. -/
def Gap2 : Prop := S41.C1 → S41.C2 → E2_marks → ∀ R, Reads R → RoundLaw R

/-- **Even levels.** Deterministic on the intersection of the almost sure sets. The disk has value ±2λ, its boundary is a loop (`withEdge` in `Reader.cell`), and no
loop of another piece surrounds the mark: this is the first loop, and `incl` is the ring chart of its inside (so the inside is `view (content p)`: compose
`chg` and loops, `P612.core_unique`). Outside: equal `dat` gives `SameOff` with the dilation 1; `E2_tree` with `StartHole` (whole disk, root 0) gives a `DMatch`,
`E2_ring` turns it into equal outsides. -/
def Gap4 : Prop := HoleAll → E2_tree → E2_ring → E2_reach → ∀ R 𝒞, Reads R → S41.RemClass 𝒞 → PathsGood R 𝒞 → RoundLaw R → EvenStep R

/-- **Odd levels.** The disk has value 0, no loop surrounds it, so the first loop of the disk is the one of the surface, seen through `incl` (labels: the chart
of the inside is composed with `incl`; areas: the outside of the surface contains the one of the disk). Equal outsides of the disks `c`, `c'` give a `DMatch`
between the two half-planes with a compact hole: compose the two outer ring charts; the length on the outer circle is carried by `E1_charted`, the root is
matched, and the second mark because `dat` contains both lengths. Then `E2_tree`, `E2_ring`. -/
def Gap5 : Prop := HoleAll → E1_charted → E2_tree → E2_ring → E2_reach → ∀ R 𝒞, Reads R → S41.RemClass 𝒞 → PathsGood R 𝒞 → RoundLaw R → OddStep R

/-- **Another root.** The charts at the new root are the old ones after a rotation (`P612InnerRotation`, `P612.circle_rotation_push`, `P612.rim_unique`); by
`match_len` the angle outside is the label `-t` of the outside, so the new outside is a function of the old one and `t`. The new inside is
`moveRoot 2 t` with the loops turned by the same angle: `E1_marks` (the field), rotation invariance of `nest` (`S43.NestedDisk`, `LoopNames`). -/
def Gap6 : Prop := S43.NestedDisk → LoopNames → E1_marks → Turning

/-- **Areas.** The loop has area 0 (independent of the field, Lebesgue null: `S01.U2_5_NullSets`, `S01.L2_5`, method of `P617.Gap3`, `P616Area`), the inside has positive
area (`S01.L2_5`, open sets), and the areas of the sides are the ones in `LoopHole`; the rings `radius n < |u| < 1` exhaust `|q| < |u| < 1` (`radius_surj`), the plane
is outside, loop, inside (`P615.flat_interior`, `P615.flat_outer`), `P99.chaos_off`. -/
def Gap7 : Prop := S01.L2_5 → S01.U2_5_NullSets → S43.NestedDisk → LoopNames → E1_marks → AreaSplit

/-- **One loop deeper.** Hypotheses of `E2_next` almost surely: `Charted` (`E1_charted`), thin traces and removable pairs (`LoopsRemovable`, `P614.Regular`,
`MoT.S15O1.ae_thin_chord`), `NegSobolev (1/8)` of the field, `HoleAll` for the cut of the deeper loop. Existence: the loop `M₁ = a(M)` is a loop of the surface
(`LoopsThrough`) of depth `n+1`; its inside chart is `a ∘ b`, so inside and labels are those of `M` (`P613NestedGeometry`, `P612.core_unique`). -/
def Gap8 : Prop := HoleAll → E1_charted → E2_next → LoopsRemovable → E2_count → E1_marks → ∀ n, NestStep n

/-- The plan of P626 proves it: in `P626.E2_hole_plan` replace `hi0.1` by the hypothesis `surroundsZero _` (10 lines, then the
gaps of P626). -/
def Gap3 : Prop := HoleAll

theorem hole_first (h : HoleAll) : E2_hole := fun l hl => (h l hl).mono fun _ hx i hi => hx i hi.1

/-- Free at depth 0. -/
theorem free_zero (g2 : Gap2) (g4 : Gap4) (g5 : Gap5) (hT : Turning) (hA : AreaSplit) (hh : HoleAll)
    (c1 : S41.C1) (c2 : S41.C2) (rem : S41.LinesRemovable) (marks : E2_marks) (reach : E2_reach) (succ : E2_success) (loops : E2_loops) (tree : E2_tree)
    (ring : E2_ring) (charted : E1_charted) (C : CutReader 0) : FreeAt C := by
  obtain ⟨R, hR⟩ := loops
  obtain ⟨𝒞, h𝒞, hP⟩ := paths_good c1 c2 rem
  have hL := g2 c1 c2 marks R hR
  have he := g4 hh tree ring reach R 𝒞 hR h𝒞 (hP R hR) hL
  have ho := g5 hh charted tree ring reach R 𝒞 hR h𝒞 (hP R hR) hL
  exact free_of_tests hA fun hM T l hl => le_antisymm (contraction hL he ho hT reach succ hA C hM T hl) (contraction hL he ho hT reach succ hA C hM T.symm hl)

theorem E2_first_plan (g1 : Gap1) (g2 : Gap2) (g4 : Gap4) (g5 : Gap5) (g6 : Gap6) (g7 : Gap7) (g3 : Gap3)
    (c1 : S41.C1) (c2 : S41.C2) (rem : S41.LinesRemovable) (marks : E2_marks) (reach : E2_reach) (succ : E2_success) (loops : E2_loops) (tree : E2_tree)
    (ring : E2_ring) (charted : E1_charted) (l25 : S01.L2_5) (null : S01.U2_5_NullSets) (count : E2_count) (nested : S43.NestedDisk) (names : LoopNames) (m1 : E1_marks) :
    S49.E2_first := by
  intro l hl
  obtain ⟨C⟩ := g1 g3 count 0
  have h := free_zero g2 g4 g5 (g6 nested names m1) (g7 l25 null nested names m1) g3 c1 c2 rem marks reach succ loops tree ring charted C
  exact ⟨cutLaw C l, cutLaw_cut count C hl, cutLaw_free h hl⟩

/-- The cut at all loops from the cuts at all depths. -/
theorem sum_cut (count : E2_count) {l : ℝ} {J : ℕ → Measure (Rec pWin)} (h : ∀ n, DiskCut l (aroundAt n) (J n)) : DiskCut l around (Measure.sum J) := by
  have hm : Measurable (Prod.fst : Rec pWin → _) := measurable_fst
  refine ⟨count.1, ?_, ⟨?_, ?_, ?_, ?_⟩, Measure.ae_sum_iff.2 fun n => (h n).valid, fun G hG => ?_⟩
  · rw [Measure.map_sum hm.aemeasurable]
    simp only [(h _).base]
    ext s hs
    have mk1 : ∀ x : Fld pWin × LoopCollection, Measurable (Prod.mk x : Loop → _) := fun x => measurable_prodMk_left
    have mb : ∀ N, Measurable (counting N) → Measurable fun x : Fld pWin × LoopCollection => (counting N x.2).map (Prod.mk x) := fun N hN => by
      haveI := P612.countKernel_sfinite hN
      refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
      have : (fun x : Fld pWin × LoopCollection => (counting N x.2).map (Prod.mk x) t) = fun x =>
          (((P612.countKernel hN).comap Prod.snd measurable_snd : Kernel (Fld pWin × LoopCollection) Loop) x) (Prod.mk x ⁻¹' t) := by
        funext x; rw [Measure.map_apply (mk1 x) ht]; rfl
      rw [this]
      exact Kernel.measurable_kernel_prodMk_left ht
    rw [Measure.sum_apply _ hs, Measure.bind_apply hs (mb _ count.1).aemeasurable]
    simp_rw [fun n => Measure.bind_apply hs (mb _ (count.2.1 n)).aemeasurable (m := (discLaw 2 l).prod nest)]
    have mc : ∀ n, AEMeasurable (fun x : Fld pWin × LoopCollection => (counting (aroundAt n) x.2).map (Prod.mk x) s) ((discLaw 2 l).prod nest) := fun n =>
      ((Measure.measurable_coe hs).comp (mb _ (count.2.1 n))).aemeasurable
    rw [← lintegral_tsum mc]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae count.2.2.1] with x hx
    rw [hx.2, Measure.map_apply (mk1 x) hs, Measure.sum_apply _ (mk1 x hs)]
    exact tsum_congr fun n => Measure.map_apply (mk1 x) hs
  · exact aemeasurable_sum_measure_iff.2 fun n => (h n).meas.1
  · exact aemeasurable_sum_measure_iff.2 fun n => (h n).meas.2.1
  · exact aemeasurable_sum_measure_iff.2 fun n => (h n).meas.2.2.1
  · exact aemeasurable_sum_measure_iff.2 fun n => (h n).meas.2.2.2
  · rw [lintegral_sum_measure, lintegral_sum_measure]
    exact tsum_congr fun n => (h n).uniform G hG

theorem E2_deep_plan (g1 : Gap1) (g2 : Gap2) (g4 : Gap4) (g5 : Gap5) (g6 : Gap6) (g7 : Gap7) (g8 : Gap8) (g3 : Gap3)
    (c1 : S41.C1) (c2 : S41.C2) (rem : S41.LinesRemovable) (marks : E2_marks) (reach : E2_reach) (succ : E2_success) (loops : E2_loops) (tree : E2_tree)
    (ring : E2_ring) (charted : E1_charted) (l25 : S01.L2_5) (null : S01.U2_5_NullSets) (count : E2_count) (nested : S43.NestedDisk) (names : LoopNames) (m1 : E1_marks)
    (next : E2_next) (lrem : LoopsRemovable) : S49.E2_deep := by
  have hA := g7 l25 null nested names m1
  have hN := g8 g3 charted next lrem count m1
  let C : ∀ n, CutReader n := fun n => (g1 g3 count n).some
  have h0 := free_zero g2 g4 g5 (g6 nested names m1) hA g3 c1 c2 rem marks reach succ loops tree ring charted (C 0)
  have hf : ∀ n, FreeAt (C n) := fun n => by
    induction n with
    | zero => exact h0
    | succ n ih => exact free_succ hA (hN n) ih h0 (C (n + 1))
  intro l hl
  exact ⟨Measure.sum fun n => cutLaw (C n) l, sum_cut count fun n => cutLaw_cut count (C n) hl, InsideFree.sum fun n => cutLaw_free (hf n) hl⟩

end CriticalFK.P615
