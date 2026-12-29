import CriticalFK.P1772Law
import CriticalFK.P1772Sweep
import CriticalFK.P1469
import CriticalFK.P1471Where
import CriticalFK.P599Cut
import CriticalFK.P551Final
import CriticalFK.P1624Plan

/-! P1772: `P1624.Gap4`. At almost every stable chart the finite maps form a run from some size on, whose limit cut is the cut of the surface
(`P599.Cut.cut_eq`); so `sweep_route` applies. The constant of the clock is 1. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1772
open I01 S08 P1153 P1159

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {m : MosaicMarks}

/-- The late part of a good sequence with convergent cuts is a run. -/
theorem late_run (g : P1469.Strong c P x t m) {C : ChartCut c} (hC : Tendsto (fun j => finiteChartCut c (x j) (P j) m) atTop (𝓝 C)) :
    ∃ N, P1819.Track c (fun j => P (j + N)) (fun j => x (j + N)) t m ∧ P560.Run c (fun j => P (j + N)) (fun j => x (j + N)) (fun _ => m) t C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((g.track.scale.eventually_gt_atTop 1).and g.track.real)
  have hs : Tendsto (fun j => j + N) atTop atTop := tendsto_add_atTop_nat N
  refine ⟨N, ⟨g.track.scale.comp hs, g.track.tree, g.track.apart, g.track.quiet, fun a => (g.track.node a).comp hs,
      fun i => hs.eventually (g.track.even i), fun j => g.track.place _, fun j => g.track.seeds _, hs.eventually g.track.real⟩,
    ⟨g.fine, ⟨g.track.scale.comp hs, fun a => (g.track.node a).comp hs, fun a ε hε => hs.eventually (g.track.ring a ε hε)⟩,
      fun n => (hN _ (Nat.le_add_left _ _)).1, fun n => g.track.place _, fun n => g.weight _, fun n => (hN _ (Nat.le_add_left _ _)).2, ?_,
      fun a => ?_, hC.comp hs⟩⟩
  · obtain ⟨δ, h1, h2⟩ := g.long
    exact ⟨δ, h1, hs.eventually h2⟩
  · obtain ⟨δ, h1, h2⟩ := g.seeds a
    exact ⟨δ, h1, hs.eventually h2⟩

/-- The cuts of the finite maps tend to the cut of the surface. -/
theorem cut_limit (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω]
    {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω} (hb : IsSurfaceBlocks κ x T F L) {c : FiniteChartCode}
    (hc : c.Separable) : ∀ᵐ z ∂allChartMeasure x.primary c,
      Tendsto (fun j => finiteChartCut c (x.primary.finite j z.1) (x.primary.scale j) z.2) atTop (𝓝 (L.cut c z)) := by
  have hp := P599.marked_of_surface κ x hb.1
  obtain ⟨A, mA, hA⟩ := P1468.Gap1_of h1 h3 κ c hc
  obtain ⟨B, mB, hB⟩ := P1469.Gap2_of h1 h3 κ c hc
  have hlim : ∀ᵐ z ∂allChartMeasure x.primary c, Tendsto (fun j => finiteChartCut c (x.primary.finite j z.1) (x.primary.scale j) z.2) atTop
      (𝓝 ((fun q => (A (P599.treeMarks q), B (P599.treeMarks q)) : SurfaceInput × MosaicMarks → ChartCut c) (markedInput x z))) := by
    filter_upwards [hA Ω x.primary hp, hB Ω x.primary hp] with z q1 q2 using q1.prodMk_nhds q2
  have he := P599.Cut.cut_eq P967.cut_borel P551.BlockReadoutBorel_of hb c _
    ((mA.comp P599.treeMarks_measurable).prodMk (mB.comp P599.treeMarks_measurable)) hlim
  filter_upwards [hlim, he] with z q1 q2
  rw [q2]
  exact q1

/-- **`P1624.Gap4`: every sweep of a block is a route.** -/
theorem Gap4_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1624.Gap4 := by
  refine ⟨1, fun κ Ω _ x T F L hb c hc _ => ?_⟩
  have hp := P599.marked_of_surface κ x hb.1
  have X := (P1468.kind_ae h1 h3 hp).1
  have := X.prob
  have := P599.Cut.markLaw_sfinite
  obtain ⟨B, -, hg, hB⟩ := P1469.good_set h1 h3 hp
  refine (ae_allCharts x.primary c _).2 fun bound => ?_
  have hS : MeasurableSet (stableChartEvent x.primary c bound) := measurableSet_setOfPred.2
    (P1819.ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable x.primary c bound j (X.finite j)))
  have hR : ∀ᵐ z ∂limitChartMeasure x.primary c bound, ∀ a v, (x.primary.limit z.1).tree a = .inr v → Route (path v) (life v) :=
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (nodes_route h1 h3 hp))
  filter_upwards [P1469.whole_ae h1 h3 hp hc hg hB bound, (ae_allCharts x.primary c _).1 (cut_limit h1 h3 hb hc) bound, hR, ae_restrict_mem hS]
    with z a1 a2 a3 hz b k i hk
  obtain ⟨w, hw⟩ := a1 hz
  obtain ⟨N, g, h⟩ := late_run (hw.strong hg X.scale) a2
  have e : P1624.sweepOwn x c b z k = {i | Owned (fun j => x.primary.scale (j + N)) (fun j => x.primary.finite (j + N) z.1) (fun _ => z.2) b k i} := by
    ext i
    exact (P1471.shift_ev (Q := fun j => (blockDiskAt (actualBlockAtom c b (x.primary.finite j z.1) (x.primary.scale j) z.2) i).2.1 = true ∧
      (blockDiskAt (actualBlockAtom c b (x.primary.finite j z.1) (x.primary.scale j) z.2) i).2.2.1 = k) N).symm
  rw [e]
  exact sweep_route g h a3 hk

end CriticalFK.P1772
#check (CriticalFK.P1772.Gap4_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P1624.Gap4)
#print axioms CriticalFK.P1772.Gap4_of
