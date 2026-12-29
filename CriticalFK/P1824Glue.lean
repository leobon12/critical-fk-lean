import CriticalFK.P1824Limit
import CriticalFK.P1822Glue
import CriticalFK.P1160Quiet

/-! P1824: `P1621.Gap6` from two statements: every flag has a corner in a sweep or a terminal (`LateCovers`), and the limit cell
of a positive node is a side of a loop (`P1822.NodeIsSide`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1824
open I01 P701 P1822
open P591 (placesOf uncovered)

/-- Is the address in the Borel set of nodes outside of the block? -/
def outside (c : FiniteChartCode) (b : Fin c.blocks) (e : S12.Address) (v : ChartView) : Prop := (v.1.2, v.2) ∈ outSet c b e

theorem outside_measurable (c : FiniteChartCode) (b : Fin c.blocks) (e : S12.Address) : Measurable (outside c b e) :=
  measurableSet_setOfPred.1 ((measurable_fst.snd.prodMk measurable_snd : Measurable fun v : ChartView => (v.1.2, v.2)) (outSet_measurable c b e))

theorem sidesOf_open (s : ST2.State × ST3.LoopCollection) (h : ℝ) (A : ℝ≥0∞) : IsOpen (sidesOf s h A) := by
  refine isOpen_iff_mem_nhds.2 fun z ⟨i, b, h1, h2⟩ => ?_
  exact Filter.mem_of_superset ((side_open _ _).mem_nhds h1) fun w hw => ⟨i, b, hw, h2⟩

section
variable {Ω : Type} [MeasurableSpace Ω]

/-- At a good sample the reader gives the places of the limit of the uncovered flags. -/
theorem read_at {x : RawSurfaceData Ω} {c : FiniteChartCode} {b : Fin c.blocks} {s : Ω × MosaicMarks}
    {D : S12.Address → ChartView → Prop} (hy : P705.GoodSample (x.sphere s.1).1)
    (hD : ∀ e, LateOut x c b e s ↔ D e (chartView x s))
    (hB : (spatialUpperLimit fun j => x.primary.placement s.1 j '' uncovered c b (x.primary.finite j s.1) (x.primary.scale j) s.2) =
      ⋂ n : ℕ, closure (⋃ e ∈ {e | n ≤ Encodable.encode e ∧ Node (x.primary.limit s.1).tree e ∧ LateOut x c b e s},
        limitCell x s.1 e))
    (hS : ∀ e, Node (x.primary.limit s.1).tree e →
      limitCell x s.1 e = closure (sidesOf (x.sphere s.1).1.1 (x.height s.1) (nodeArea (x.primary.limit s.1).tree e))) :
    placesOf (spatialUpperLimit fun j => gaugePlacement .marks x s.1 j ''
      uncovered c b (x.primary.finite j s.1) (x.primary.scale j) s.2) = placesOf (leftBy D (chartView x s)) := by
  let g := gaugeMap .marks (x.sphere s.1).1
  rw [P591.gaugePlacement_image, hB]
  congr 1
  rw [image_iInter g.bijective]
  refine iInter_congr fun n => ?_
  have h1 : g '' closure (⋃ e ∈ {e | n ≤ Encodable.encode e ∧ Node (x.primary.limit s.1).tree e ∧ LateOut x c b e s},
      limitCell x s.1 e) = closure (⋃ e ∈ {e | n ≤ Encodable.encode e ∧ Node (x.primary.limit s.1).tree e ∧
        LateOut x c b e s}, g '' limitCell x s.1 e) := by
    rw [g.image_closure, image_iUnion₂]
  refine h1.trans ?_
  have h2 : {e | n ≤ Encodable.encode e ∧ Node (x.primary.limit s.1).tree e ∧ LateOut x c b e s} =
      {e | n ≤ Encodable.encode e ∧ Node (chartView x s).1.2 e ∧ D e (chartView x s)} := by
    ext e
    exact and_congr_right fun _ => and_congr_right fun _ => hD e
  rw [← h2]
  refine closure_union _ _ _ fun e he => ?_
  rw [hS e he.2.1, g.image_closure]
  exact congrArg closure (sides_gauge hy _ _).symm

/-- The places of the uncovered flags of one surface, by a reader which does not depend on the surface. -/
theorem places_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hC : S02.T1_1) (hC' : S02.CLE4SphereLaw)
    (h9 : S08.P5_9) (hcov : LateCovers) (hS : NodeIsSide) {κ : SurfaceKind} {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders}
    {L : BlockLimits Ω} (hx : IsSurfaceBlocks κ x T F L) {c : FiniteChartCode} (hc : c.Separable) (b : Fin c.blocks) :
    ∀ᵐ s ∂allChartMeasure x.primary c, placesOf (spatialUpperLimit fun j => gaugePlacement .marks x s.1 j ''
      uncovered c b (x.primary.finite j s.1) (x.primary.scale j) s.2) = placesOf (leftBy (outside c b) (chartView x s)) := by
  have := P599.Cut.markLaw_sfinite
  have := (P589.surface_core κ x hx.1).1
  have hsm := sample_ae h1 h3 hC h9 hx.1
  have ht : Measurable fun ω => (x.primary.limit ω).tree := (P589.surface_core κ x hx.1).2.1.fst
  have hq := P1160.quiet_ae ht (hsm.mono fun ω S => S.fine.good)
  refine on_charts hx c ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsm, hq, hcov κ Ω x hx.1 c, out_read h1 h3 hx.1 hc,
    Measure.quasiMeasurePreserving_fst.ae ((good_surface hC' h9 hx.1).and (hS κ Ω x hx.1))] with s a1 a2 a3 a4 a5 hR
  refine read_at a5.1 (fun e => (a4 hR b e).2) (limit_eq a1 a2 hR b (a3 hR) (fun l => (a4 hR b l).1) fun e he => ?_) a5.2
  exact ⟨_, sidesOf_open _ _ _, a5.2 e he⟩

end

/-- **`P1621.Gap6` from the two statements.** -/
theorem outside_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hC : S02.T1_1) (hC' : S02.CLE4SphereLaw)
    (h9 : S08.P5_9) (hcov : LateCovers) (hS : NodeIsSide) : CriticalFK.P1621.Gap6 := by
  intro c hc b κ κ' Ω Ω' _ _ x y T T' F F' L N hx hy hk
  exact ⟨fun v => placesOf (leftBy (outside c b) v), leftBy_measurable (outside_measurable c b),
    places_ae h1 h3 hC hC' h9 hcov hS hx hc.1 b, places_ae h1 h3 hC hC' h9 hcov hS hy hc.1 b⟩

end CriticalFK.P1824
#print axioms CriticalFK.P1824.outside_of
