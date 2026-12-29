import CriticalFK.P229Track

/-! P229: the source of a remaining disk is the limit of the points which are cut off just
afterwards. So it is read from the decreasing family of the remaining domains alone. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P229
open S05
open S04 (autMap)
open P106 (Gen drv dom)
open P100 (hc state)

variable {d : MarkedD} {g : Geometry}

/-- Small hulls after time `s`, in the coordinate of the remaining half-plane. -/
theorem small_after (hg : Gen g) (s : ℝ≥0) {ρ : ℝ} (hρ : 0 < ρ) : ∃ δ > (0 : ℝ≥0), ∀ t, s ≤ t →
    t < s + δ → ∀ w ∈ QuantumZipper.H, QuantumZipper.fwdMapInv (drv g) s w ∉ dom g t → ‖w‖ < ρ := by
  let W : ℝ → ℝ := fun r => drv g (s + r) - drv g s
  have hW : Continuous W := (hg.drv_cont.comp (by fun_prop)).sub continuous_const
  have hW0 : W 0 = 0 := by simp [W]
  obtain ⟨η, hη, h1⟩ := Metric.continuousAt_iff.1 hW.continuousAt (ρ / 16) (by positivity)
  rw [hW0] at h1
  let δ : ℝ≥0 := ⟨min η ((ρ / 16) ^ 2), le_min hη.le (by positivity)⟩
  have hδ : 0 < δ := by
    show (0 : ℝ) < min η ((ρ / 16) ^ 2)
    exact lt_min hη (by positivity)
  refine ⟨δ, hδ, fun t hst ht w hw hn => ?_⟩
  by_contra hw2
  rw [not_lt] at hw2
  set u : ℝ := (t : ℝ) - s with hu
  have hu0 : 0 ≤ u := sub_nonneg.2 (NNReal.coe_le_coe.2 hst)
  have hu1 : u < min η ((ρ / 16) ^ 2) := by
    have : (t : ℝ) < (s : ℝ) + min η ((ρ / 16) ^ 2) := by exact_mod_cast ht
    linarith
  have hM : ∀ r ∈ Icc (0 : ℝ) u, |W r| ≤ ρ / 16 := fun r hr => by
    have h2 := h1 (x := r) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      exact hr.2.trans_lt (hu1.trans_le (min_le_left _ _)))
    rw [Real.dist_eq, sub_zero] at h2
    exact h2.le
  have hsq : Real.sqrt u ≤ ρ / 16 := by
    rw [Real.sqrt_le_left (by positivity)]
    exact (hu1.trans_le (min_le_right _ _)).le
  have hnot : w ∉ QuantumZipper.fwdHull W u := by
    refine (QuantumZipper.CoreArc.fwd_far hW hu0 hM hw ?_).1
    nlinarith
  have hp := P106.inv_mem hg s hw
  set p := QuantumZipper.fwdMapInv (drv g) s w with hpdef
  have hp1 : p ∈ QuantumZipper.H := hp.1
  obtain ⟨v, hv⟩ := QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull s.coe_nonneg hp1 hp.2
  have h3 := QuantumZipper.swallowTime_shift hg.drv_cont hp1 s.coe_nonneg ⟨v, hv⟩
  rw [QuantumZipper.RS.fwdMap_fwdMapInv hg.drv_cont hg.drv_zero s.coe_nonneg hw] at h3
  have h4 : QuantumZipper.swallowTime (drv g) p ≤ ENNReal.ofReal t := by
    by_contra hc
    exact hn ⟨hp1, fun h => hc h.2⟩
  have h5 : ENNReal.ofReal u < QuantumZipper.swallowTime W w := by
    by_contra hc
    exact hnot ⟨hw, not_lt.1 hc⟩
  have h6 : ENNReal.ofReal t = ENNReal.ofReal s + ENNReal.ofReal u := by
    rw [← ENNReal.ofReal_add s.coe_nonneg hu0, hu, add_sub_cancel]
  rw [h3, h6] at h4
  exact absurd ((ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 h4) (not_le.2 h5)

/-- **The source is the place of the first losses.** -/
theorem source_limit (hd : P112.Marks d) (hg : Gen g) (s : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ≥0), ∀ t, s ≤ t → t < s + δ → ∀ z ∈ IGBlueprint.D,
      componentChart (targetComponent d g s) z ∉ targetComponent d g t →
        ‖z - (state 2 d g s).1.2‖ < ε := by
  obtain ⟨θ, hθ⟩ := P100.chart_theta hd hg s
  have hsrc := P100.state_source (γ := 2) hd hg s hθ
  have hF := P100.target_chart hd hg s
  have c0 : S04.cayley 0 = -1 := by simp [S04.cayley]
  have hcont : ContinuousWithinAt (fun w => autMap θ (S04.cayley w)) QuantumZipper.H 0 := by
    have h1 : ContinuousAt S04.cayley 0 := by
      unfold S04.cayley
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    have h2 := P100.aut_cont θ (S04.cayley 0) (by rw [c0]; simp)
    exact h2.comp h1.continuousWithinAt fun w hw =>
      mem_closedBall_zero_iff.2 (P100.cayley_inside hw).le
  obtain ⟨ρ, hρ, h1⟩ := Metric.continuousWithinAt_iff.1 hcont ε hε
  obtain ⟨δ, hδ, h2⟩ := small_after hg s hρ
  refine ⟨δ, hδ, fun t hst ht z hz hn => ?_⟩
  -- the half-plane coordinate of `z`
  obtain ⟨y, hy, e1⟩ : ∃ y ∈ IGBlueprint.D, autMap θ y = z :=
    ⟨autMap (P88.autI θ) z, P100.aut_ball _ hz, P100.aut_right θ (P100.mem_D.1 hz).le⟩
  obtain ⟨w, hw, e2⟩ := P106.cayley_bij.surjOn hy
  have e3 : componentChart (targetComponent d g s) z = hc d g s w := by
    rw [← e1, ← e2]; exact hθ w hw
  have hw2 : QuantumZipper.fwdMapInv (drv g) s w ∉ dom g t := fun h => by
    refine hn ?_
    rw [e3, P110.target_dom hd hg]
    exact ⟨_, h, rfl⟩
  have h3 := h1 hw (by rw [dist_zero_right]; exact h2 t hst ht w hw hw2)
  rw [hsrc, ← c0, ← e1, ← e2, ← dist_eq_norm]
  exact h3

end CriticalFK.P229
