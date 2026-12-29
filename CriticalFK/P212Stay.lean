import CriticalFK.P114Born

/-! P212: after a region is cut off the trace never enters it. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P212
open CriticalFK.S05
open P112 (Marks)
open P106 (Gen drv dom)
open P114 (Ma)
open QuantumZipper (fwdHull)

variable {d : MarkedD} {g : Geometry}

theorem hull_mono (g : Geometry) {s t : ℝ≥0} (h : s ≤ t) : dom g t ⊆ dom g s := fun _ hz =>
  ⟨hz.1, fun k => hz.2 (QuantumZipper.fwdHull_mono.1 (NNReal.coe_le_coe.2 h) k)⟩

/-- The remaining domain shrinks strictly. -/
theorem dom_ne (hg : Gen g) {s t : ℝ≥0} (h : s < t) : dom g s ≠ dom g t := by
  intro e
  have h1 : ∀ r : ℝ≥0, fwdHull (drv g) r = QuantumZipper.H \ dom g r := fun r => by
    unfold dom; rw [sdiff_sdiff_right_self]; exact (inter_eq_right.2 (QuantumZipper.fwdHull_mono.2 _)).symm
  have h2 := IGBlueprint.Lib.N4_1Chain.hcapSet_fwdHull hg.drv_cont hg.drv_zero s.2
  have h3 := IGBlueprint.Lib.N4_1Chain.hcapSet_fwdHull hg.drv_cont hg.drv_zero t.2
  have h4 : fwdHull (drv g) s = fwdHull (drv g) t := by rw [h1, h1, e]
  have h5 : (s : ℝ) < t := h
  have h6 := h2.symm.trans ((congrArg _ h4).trans h3)
  have h7 : ((s : ℝ≥0) : ℝ) = t := by simpa using h6
  exact h5.ne h7

/-- **The trace stays in the closure of the remaining domain.** -/
theorem full_stay (hg : Gen g) {s t : ℝ≥0} (hst : s ≤ t) : g.full t ∈ closure (dom g s) := by
  by_contra hn
  have hO : IsOpen (closure (dom g s))ᶜ := isClosed_closure.isOpen_compl
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hO.preimage hg.tame.1) t hn
  rcases hst.eq_or_lt with rfl | hlt
  · -- at time s itself: the later domains agree
    set r : ℝ≥0 := s + (δ / 2).toNNReal with hr
    have h0 : 0 < (δ / 2).toNNReal := Real.toNNReal_pos.2 (by positivity)
    have hsr : s < r := lt_add_of_pos_right _ h0
    refine dom_ne hg hsr (Subset.antisymm ?_ (hull_mono g hsr.le))
    obtain ⟨z, hz, he⟩ := P106.dom_comp hg r
    have hzs := hull_mono g hsr.le hz
    have hc : IsPreconnected (dom g s) := by
      rw [← P114.dom_component hg s hzs]; exact isPreconnected_connectedComponentIn
    rw [← P114.dom_component hg r hz]
    refine hc.subset_connectedComponentIn hzs fun w hw => ⟨hw.1, ?_⟩
    rintro ⟨u, hu, rfl⟩
    rcases le_or_gt u s with hus | hus
    · have := (P114.dom_component hg s hzs).symm ▸ hw
      exact (connectedComponentIn_subset _ _ this).2 ⟨u, ⟨zero_le, hus⟩, rfl⟩
    · refine hb ?_ (subset_closure hw)
      rw [Metric.mem_ball, NNReal.dist_eq, abs_of_pos (sub_pos.2 (NNReal.coe_lt_coe.2 hus))]
      have : (u : ℝ) ≤ s + δ / 2 := by
        have := NNReal.coe_le_coe.2 hu.2
        rw [hr, NNReal.coe_add, Real.coe_toNNReal _ (by positivity)] at this
        exact this
      linarith
  · set r : ℝ≥0 := max s (t - (δ / 2).toNNReal) with hr
    have h0 : 0 < (δ / 2).toNNReal := Real.toNNReal_pos.2 (by positivity)
    have hrt : r < t := max_lt hlt (tsub_lt_self (bot_le.trans_lt hlt) h0)
    have hsr : s ≤ r := le_max_left _ _
    refine dom_ne hg hrt (Subset.antisymm ?_ (hull_mono g hrt.le))
    obtain ⟨z, hz, he⟩ := P106.dom_comp hg t
    have hzs := hull_mono g hrt.le hz
    have hc : IsPreconnected (dom g r) := by
      rw [← P114.dom_component hg r hzs]; exact isPreconnected_connectedComponentIn
    rw [← P114.dom_component hg t hz]
    refine hc.subset_connectedComponentIn hzs fun w hw => ⟨hw.1, ?_⟩
    rintro ⟨u, hu, rfl⟩
    rcases le_or_gt u r with hus | hus
    · have := (P114.dom_component hg r hzs).symm ▸ hw
      exact (connectedComponentIn_subset _ _ this).2 ⟨u, ⟨zero_le, hus⟩, rfl⟩
    · refine hb ?_ (subset_closure (hull_mono g hsr hw))
      rw [Metric.mem_ball, NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hu.2))]
      have h3 : t ≤ r + (δ / 2).toNNReal := tsub_le_iff_right.1 (le_max_right _ _)
      have h4 := NNReal.coe_le_coe.2 h3
      rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity)] at h4
      have h5 : (r : ℝ) < u := hus
      linarith

/-- The same in the disk. -/
theorem trace_stay (hd : Marks d) (hg : Gen g) {s t : ℝ≥0} (hst : s ≤ t) :
    parentTrace d g t ∈ closure (targetComponent d g s) := by
  rw [P114.ma_trace hd hg.tame, P114.target_ma hd hg]
  have h1 := full_stay hg hst
  have hc : ContinuousWithinAt (Ma d) (dom g s) (g.full t) :=
    (P114.ma_diff hd (hg.tame.2 t)).continuousAt.continuousWithinAt
  exact hc.mem_closure_image h1

/-- **No visit after the cut.** -/
theorem no_return (hd : Marks d) (hg : Gen g) {s t : ℝ≥0} (hst : s ≤ t) {U : Set ℂ} (hU : IsOpen U)
    (h : Disjoint U (targetComponent d g s)) : parentTrace d g t ∉ U := fun hin =>
  disjoint_left.1 (h.closure_right hU) hin (trace_stay hd hg hst)

end CriticalFK.P212
