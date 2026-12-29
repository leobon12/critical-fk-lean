import CriticalFK.P1159Defs
import CriticalFK.P1380

/-! P1159: the survivor of a route is small against the scale, since the limit path ends at zero. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1159
open I01 S08 P1153

section one
variable {p : PrimaryData Unit}

/-- The survivor at the end of a route is small. -/
theorem survivor_small (hP : Tendsto p.scale atTop atTop) (ht : TreeGood (p.limit ()).tree) {a : S12.Address} {v}
    (hv : (p.limit ()).tree a = .inr v)
    (hn : Tendsto (fun j => finitePrimary (p.finite j ()) (p.scale j) (pairAreaUnit (p.scale j)) a)
      atTop (𝓝 ((p.limit ()).tree a))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ c d, finiteCaller (p.finite j ()) a = some c → terminalCaller (p.finite j ()).2.1 c = some d →
      (d.disk.filling.1 : ℝ) < ε * p.scale j := by
  obtain ⟨v', hv', hfin, hpos, -⟩ := ht.node a
  cases Sum.inr.inj (hv.symm.trans hv')
  have hlife : 0 < (life v).toReal := by
    refine ENNReal.toReal_pos (fun h0 => ?_) hfin
    have := ht.stop a v hv 0 (by rw [h0]; exact zero_le)
    unfold tot at hpos
    rw [this] at hpos
    simp at hpos
  obtain ⟨-, h2, h3⟩ := node_parts hP hv hn hfin
  set K : ℝ≥0 := (life v).toNNReal + 1
  have hK : (K : ℝ) = (life v).toReal + 1 := by simp [K, ENNReal.toReal]
  have hK0 : path v K = 0 := ht.stop a v hv K (by
    rw [← ENNReal.coe_toNNReal hfin]; exact_mod_cast le_self_add)
  have hδ : 0 < min (ε / 4) (1 / 2) := by positivity
  filter_upwards [h3 _ hδ K, h2.eventually_lt_const (show (life v).toReal < (life v).toReal + 1 / 2 by linarith),
    h2.eventually_const_lt hlife, hP.eventually_gt_atTop 1, hP.eventually_gt_atTop (4 / ε)] with j h4 h5 h6 h7 h9 c d hc hd
  have htr : requestTrace (p.finite j ()) a = callerTrace (p.finite j ()).2.1 c := by simp [requestTrace, hc]
  rw [htr] at h5 h6
  have hT : 0 < T p j := P163.clock_pos h7
  have hP0 : 0 < p.scale j := one_pos.trans h7
  have hne : callerTrace (p.finite j ()).2.1 c ≠ [] := by
    intro h; rw [h] at h6; simp at h6
  obtain ⟨l, l1, l2⟩ := h4 c hc
  have l3 := l2 K le_rfl
  rw [hK0, P661.callerPath_eq] at l3
  have l4 := tot_dist (P661.sidesPath (p.scale j) (P661.callerSides (p.finite j ()).2.1 c) (l K)) 0
  have l5 : tot (P661.sidesPath (p.scale j) (P661.callerSides (p.finite j ()).2.1 c)) (l K) ≤ 2 * (ε / 4) := by
    have := (le_abs_self _).trans l4
    simp only [PiLp.zero_apply, add_zero, sub_zero] at this
    unfold tot
    linarith [min_le_left (ε / 4) (1 / 2 : ℝ)]
  rw [tot_sides h7] at l5
  set i := ⌊l K / P163.clockMesh (p.scale j)⌋₊
  have hi : (S48.callerSteps (p.finite j ()).2.1 c).length ≤ i := by
    rw [P910.steps_length]
    refine Nat.le_floor ?_
    have hm : (P163.clockMesh (p.scale j) : ℝ) = 1 / T p j := Real.coe_toNNReal _ (by positivity)
    rw [← NNReal.coe_le_coe, NNReal.coe_div, hm, div_div_eq_mul_div, div_one, NNReal.coe_natCast]
    have k1 := (abs_le.1 (l1 K)).1
    rw [hK] at k1
    have k2 := min_le_right (ε / 4) (1 / 2 : ℝ)
    rw [div_lt_iff₀ hT] at h5
    nlinarith
  have hrun := P661.callerSides_run (p.finite j ()).2.1 c i
  rw [List.take_of_length_le hi] at hrun
  have hp := P910.terminal_perimeter hd hne
  rw [hrun] at hp
  unfold sum at l5
  rw [div_le_iff₀ hP0] at l5
  have h8 : (d.disk.filling.1 : ℝ) = (P661.callerSides (p.finite j ()).2.1 c i).left + (P661.callerSides (p.finite j ()).2.1 c i).right + 2 := by
    rw [← hp]; simp [SideLengths.perimeter]
  rw [h8]
  rw [div_lt_iff₀ hε] at h9
  nlinarith

end one
end CriticalFK.P1159
#print axioms CriticalFK.P1159.survivor_small
