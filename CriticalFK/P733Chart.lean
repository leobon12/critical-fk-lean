import CriticalFK.P468PlanCore
import CriticalFK.P212Tame

/-! P733: the disk chart of an occupied cell, continuous and injective on the closed disk. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped Classical ENNReal NNReal
namespace CriticalFK.P733
open S44 P25 P468 S05
open N5_3Fin (ofRound toRound)

/-- An occupied cell has a chart which is injective up to the boundary. -/
theorem cell_gd {s : Side} {x : Duo} {ω : Om} (T : TreeData x ω) (N : NodesGood x)
    {σ : List ℕ} {v : Node} (hv : cell s x σ = some v) : Gd v.chart := by
  obtain ⟨τ, k, hm⟩ := cell_match_forward (N s) T.loops.1 T.lines T.pockets hv
  obtain ⟨a, ha, hh⟩ := hm.chart
  have hG : Gd (cuttingTree.ch ((s, k) :: beadAddress s τ) ω) := cuttingTree_ok.gd _ _
  have hc := cell_charted hv
  refine ⟨cell_cont hv, fun p hp q hq e => ?_, hc.maps, hc.conf.diff⟩
  rw [hh hp, hh hq] at e
  exact S16RB.mul_inj (Complex.ofReal_ne_zero.2 ha.ne')
    (hG.inj (mul_half_closure ha hp) (mul_half_closure ha hq) e)

variable {d : MarkedD}

theorem parent_moS (hd : P112.Marks d) :
    EqOn (parentChart d) (P110.MoS d.1.2 (P101.mid d.1.2 d.2)) (closure half) := by
  intro p hp
  rcases N5_3Fin.closed_half_cases hp with rfl | ⟨z, hz, rfl⟩
  · rw [P110.moS_pole, P101.mid_sq hd.1 hd.2.1]
    exact (P212.parentChart_spec hd.1 hd.2.1 hd.2.2).2.2
  · exact P100.parent_pt hd hz

theorem parent_ne (hd : P112.Marks d) {p : Sph} (hp : p ∈ closure half) : parentChart d p ≠ pole := by
  rw [parent_moS hd hp]
  rcases N5_3Fin.closed_half_cases hp with rfl | ⟨z, hz, rfl⟩ <;> exact OnePoint.coe_ne_infty _

theorem parent_inj (hd : P112.Marks d) : InjOn (parentChart d) (closure half) := by
  have h1 := P101.mid_norm d.1.2 d.2
  have h2 := P101.mid_im hd.1 hd.2.1 hd.2.2
  intro p hp q hq e
  rw [parent_moS hd hp, parent_moS hd hq] at e
  rcases N5_3Fin.closed_half_cases hp with rfl | ⟨z, hz, rfl⟩ <;>
    rcases N5_3Fin.closed_half_cases hq with rfl | ⟨w, hw, rfl⟩
  · rfl
  · exact absurd (OnePoint.coe_injective e).symm (P110.mo_ne hd.1 h1 h2 hw)
  · exact absurd (OnePoint.coe_injective e) (P110.mo_ne hd.1 h1 h2 hz)
  · exact congrArg pt (P110.mo_inj hd.1 h1 h2 hz hw (OnePoint.coe_injective e))

theorem pt_value {p : Sph} (hp : p ≠ pole) : pt (value p) = p := by
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
  rfl

/-- The chart `G` of a cell, read from the closed disk into the closed parent disk. -/
def cellDisk (d : MarkedD) (G : SphereMap) (z : ℂ) : ℂ := value (parentChart d (G (ofRound z)))

variable {G : SphereMap}

theorem round_mem (hG : Gd G) {z : ℂ} (hz : ‖z‖ ≤ 1) : G (ofRound z) ∈ closure half :=
  maps_closure_half hG.cont hG.maps (N5_3Fin.ofRound_mem hz)

theorem pt_cellDisk (hd : P112.Marks d) (hG : Gd G) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    pt (cellDisk d G z) = parentChart d (G (ofRound z)) :=
  pt_value (parent_ne hd (round_mem hG hz))

theorem cellDisk_inj (hd : P112.Marks d) (hG : Gd G) : InjOn (cellDisk d G) (Metric.closedBall 0 1) := by
  intro z hz w hw e
  have hz' := mem_closedBall_zero_iff.1 hz
  have hw' := mem_closedBall_zero_iff.1 hw
  have h := congrArg pt e
  rw [pt_cellDisk hd hG hz', pt_cellDisk hd hG hw'] at h
  have h2 := hG.inj (N5_3Fin.ofRound_mem hz') (N5_3Fin.ofRound_mem hw')
    (parent_inj hd (round_mem hG hz') (round_mem hG hw') h)
  rw [← N5_3Fin.toRound_ofRound z, h2, N5_3Fin.toRound_ofRound]

theorem cellDisk_ball (hd : P112.Marks d) (hG : Gd G) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    cellDisk d G z = P114.Ma d (localCoord G (S04.uncayley z)) := by
  have hu : S04.uncayley z ∈ H := QuantumZipper.CA.cayleyInv_mem_H hz
  unfold cellDisk
  rw [N5_3Fin.ofRound_ball hz]
  change value (parentChart d (G (pt (S04.uncayley z)))) = _
  rw [(hG.coe hu).2]
  exact P114.ma_chart hd (le_of_lt (hG.coe hu).1)

theorem cellDisk_cont (hd : P112.Marks d) (hG : Gd G) :
    ContinuousOn (cellDisk d G) (Metric.closedBall 0 1) := by
  have h1 : ContinuousOn (fun z => G (ofRound z)) (Metric.closedBall 0 1) :=
    hG.cont.comp N5_3Fin.continuousOn_ofRound fun z hz => N5_3Fin.ofRound_mem (mem_closedBall_zero_iff.1 hz)
  have h2 : ContinuousOn (parentChart d) (closure half) :=
    (P212.parentChart_spec hd.1 hd.2.1 hd.2.2).1.2
  have h3 := h2.comp h1 fun z hz => round_mem hG (mem_closedBall_zero_iff.1 hz)
  intro z hz
  have h4 : ContinuousAt value ((parentChart d ∘ fun z => G (ofRound z)) z) :=
    MoT.S16C7.value_cont (parent_ne hd (round_mem hG (mem_closedBall_zero_iff.1 hz)))
  exact h4.comp_continuousWithinAt (h3 z hz)

theorem cellDisk_cht (hd : P112.Marks d) (hG : Gd G) : P112.Cht (P114.Ma d '' V G) (cellDisk d G) := by
  have hi : cellDisk d G '' Metric.ball 0 1 = P114.Ma d '' V G := by
    rw [V, image_image]
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, QuantumZipper.CA.cayleyInv_mem_H hz, (cellDisk_ball hd hG hz).symm⟩
    · rintro _ ⟨w, hw, rfl⟩
      have hb : S04.cayley w ∈ Metric.ball (0 : ℂ) 1 := QuantumZipper.CA.cayley_mem_ball hw
      refine ⟨_, hb, ?_⟩
      rw [cellDisk_ball hd hG hb, P88.uncayley_cayley (le_of_lt hw)]
  have hc := cellDisk_cont hd hG
  have hb : BijOn (cellDisk d G) (Metric.ball 0 1) (P114.Ma d '' V G) :=
    ⟨fun z hz => hi ▸ mem_image_of_mem _ hz,
      (cellDisk_inj hd hG).mono Metric.ball_subset_closedBall, hi.ge⟩
  refine ⟨hc, ?_, hb, Subset.antisymm ?_ ?_⟩
  · have hu : DifferentiableOn ℂ S04.uncayley (Metric.ball 0 1) := by
      have h := P88.conf_uncayley.diff
      rwa [P104.ptsD] at h
    have h1 : DifferentiableOn ℂ (fun z => localCoord G (S04.uncayley z)) (Metric.ball 0 1) :=
      hG.diff.comp hu fun z hz => QuantumZipper.CA.cayleyInv_mem_H hz
    have h2 : DifferentiableOn ℂ (fun z => P114.Ma d (localCoord G (S04.uncayley z))) (Metric.ball 0 1) :=
      fun z hz => (P114.ma_diff hd (le_of_lt
        (hG.coe (QuantumZipper.CA.cayleyInv_mem_H hz)).1)).comp_differentiableWithinAt z (h1 z hz)
    exact h2.congr fun z hz => cellDisk_ball hd hG hz
  · have h := (show ContinuousOn (cellDisk d G) (closure (Metric.ball 0 1)) by
      rwa [closure_ball _ one_ne_zero]).image_closure
    rwa [closure_ball _ one_ne_zero, hi] at h
  · refine closure_minimal ?_ ((isCompact_closedBall 0 1).image_of_continuousOn hc).isClosed
    rw [← hi]
    exact image_mono Metric.ball_subset_closedBall

end CriticalFK.P733
#print axioms CriticalFK.P733.cell_gd
#print axioms CriticalFK.P733.cellDisk_cht
