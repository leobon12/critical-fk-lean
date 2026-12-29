import CriticalFK.P982Core
import CriticalFK.P100Match
import CriticalFK.P104Geo

/-! Strict earlier times keep the fork target in the surviving component. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P982
open S05 S07 P933

/-- A boundary point approached from the component has a collar if the trace avoids it. -/
theorem collar_of_closure {d : MarkedD} {g : Geometry} {s : ℝ≥0}
    (hd : P112.Marks d) (hg : P103.Tame g) {U : Set ℂ} {y : ℂ}
    (hUD : U ⊆ IGBlueprint.D) (hUT : U ⊆ targetComponent d g s)
    (hyU : y ∈ closure U) (hy : ‖y‖ = 1)
    (ha : y ∉ parentTrace d g '' Icc 0 s) :
    targetCollar (targetComponent d g s) y := by
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((P104.trace_closed hg s).isOpen_compl.mem_nhds ha)
  have hdis : Disjoint (Metric.closedBall y ε) (parentTrace d g '' Icc 0 s) :=
    disjoint_left.2 fun z hz ht => hball hz ht
  have hcap : P104.cap y ε ⊆ complementAt d g s :=
    P104.disj_compl P104.cap_sub_disk
      (inter_subset_right.trans Metric.ball_subset_closedBall) hdis
  have hcapU : P104.cap y ε ⊆ targetComponent d g s := by
    apply P104.comp_sub (P112.target_spec hd hg s).1
      (P104.cap_convex _ _).isPreconnected hcap
    obtain ⟨p, hpU, hp⟩ := Metric.mem_closure_iff.1 hyU ε hε
    exact ⟨p, ⟨hUD hpU, by simpa only [Metric.mem_ball, dist_comm] using hp⟩,
      hUT hpU⟩
  refine ⟨ε, hε, fun r hr => hcapU ?_⟩
  exact P104.radial_cap hy hε ((le_max_left _ _).trans hr.1.le) hr.2
    ((le_max_right _ _).trans_lt hr.1)

theorem fork_collar {z : Split} {c : ℝ} {a : S07.Side} {u : ℝ}
    {w : P474.FieldInput} {t : ℝ≥0} (D : ForkData z c a u w t)
    (hd : P112.Marks w.1) (hg : P100.Fair (inputGeometry c w))
    (he : P112.Marks (redirectDisk z a u w))
    (hh : P103.Tame (redirectGeometry z c a u w))
    {s : ℝ≥0} (hs : s < D.raw.time) :
    targetCollar (targetComponent w.1 (inputGeometry c w) s)
      (redirectDisk z a u w).2 := by
  obtain ⟨hq, _, er⟩ := P100.raw_iff.1 D.raw_eq
  have hin := (P112.pinch_run hd hg.1 hg.2 D.raw_eq).2.2.1
  have hroot : D.ch.disk.2 ∈ S04.boundaryCircle := by
    rw [D.pinched]
    exact hin
  have hchild : ‖(childDisk c a u w t D.ch).2‖ = 1 :=
    P91.label_mem _ hroot _
  have hchart : P112.Cht (bornRegion w.1 (inputGeometry c w) (rationalPoint D.index))
      D.ch.chart := by
    rw [D.pinched, er]
    exact hq.chart hd hg
  have hyU := hchart.bdry hchild
  rw [D.label] at hyU
  apply collar_of_closure hd hg.1 hq.sub
    (hq.early hd hg (by simpa only [er, P100.recd] using hs)) hyU he.2.1
  obtain ⟨φ, _, _, _, _, htrace⟩ := D.before
  rintro ⟨r, hr, hre⟩
  exact P112.trace_ne he hh (φ r) (((htrace r (hr.2.trans hs.le)).1).trans hre)

theorem fork_complete_lt {z : Split} {c : ℝ} {a : S07.Side} {u : ℝ}
    {w : P474.FieldInput} {t : ℝ≥0} (D : ForkData z c a u w t)
    (hd : P112.Marks w.1) (hg : P100.Fair (inputGeometry c w))
    (hc : Crossing (P474.inputPath c w) a u t)
    (hclock : Continuous (quantumClock 2 w.1 (inputGeometry c w)))
    {H : ℝ≥0} (hH : H < t) :
    completeAt 2 w.1 (inputGeometry c w) H < D.raw.time := by
  obtain ⟨hq, _, er⟩ := P100.raw_iff.1 D.raw_eq
  have hpos : 0 < D.raw.time := by
    rw [er]
    exact (hq.cut hd hg).pos
  have et : (quantumClock 2 w.1 (inputGeometry c w) D.raw.time).toNNReal = t := by
    exact (congrArg (fun ch : PinchDisk S05.D => ch.time) D.pinched).symm.trans D.time_eq
  have hqpos : 0 < quantumClock 2 w.1 (inputGeometry c w) D.raw.time :=
    Real.toNNReal_pos.1 (et.symm ▸ hc.1.1)
  have hlevel : (H : ℝ) < quantumClock 2 w.1 (inputGeometry c w) D.raw.time := by
    rw [← Real.coe_toNNReal _ hqpos.le, et]
    exact NNReal.coe_lt_coe.2 hH
  have : (𝓝[<] D.raw.time).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
  have he : ∀ᶠ s in 𝓝[<] D.raw.time,
      (H : ℝ) < quantumClock 2 w.1 (inputGeometry c w) s :=
    (hclock.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds hlevel)
  obtain ⟨s, hs, hst⟩ := (he.and self_mem_nhdsWithin).exists
  have hs' : s ∈ {r : ℝ≥0 | (H : ℝ) < quantumClock 2 w.1 (inputGeometry c w) r} := hs
  exact (show completeAt 2 w.1 (inputGeometry c w) H ≤ s from
    csInf_le (OrderBot.bddBelow _) hs').trans_lt hst

theorem fork_unseparated {z : Split} {c : ℝ} {a : S07.Side} {u : ℝ}
    {w : P474.FieldInput} {t : ℝ≥0} (D : ForkData z c a u w t)
    (hd : P112.Marks w.1) (hg : P100.Fair (inputGeometry c w))
    (he : P112.Marks (redirectDisk z a u w))
    (hh : P103.Tame (redirectGeometry z c a u w))
    (hc : Crossing (P474.inputPath c w) a u t)
    (hclock : Continuous (quantumClock 2 w.1 (inputGeometry c w)))
    {H : ℝ≥0} (hH : H < t) :
    Unseparated (S44.branchInField w.1 c w.2) (redirectDisk z a u w).2 H := by
  apply P474.unseparated_of_collar hd hg
    ((ENNReal.coe_lt_coe.2 hH).trans hc.1.2.1)
  exact fork_collar D hd hg he hh (fork_complete_lt D hd hg hc hclock hH)

end CriticalFK.P982
