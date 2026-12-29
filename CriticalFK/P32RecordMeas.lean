import CriticalFK.P32RecordShift

/-! Countable observation of the Cauchy record set. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.RecordPath
open MoT.Lev MoT.S32L1A
variable {y : ℝ≥0 → ℝ}

theorem Good.exists_times (h : Good y) {s t u : ℝ≥0} (hu : u ∈ Icc s t) {c : ℝ} (hc : y u < c) : ∃ r ∈ times s t, y r < c := by
  rcases eq_or_lt_of_le hu.2 with rfl | hut
  · exact ⟨u, .inl (.inr rfl), hc⟩
  · have h1 : ∀ᶠ r in 𝓝[>] u, y r < c := ((h.right u).mono Ioi_subset_Ici_self).tendsto.eventually (gt_mem_nhds hc)
    obtain ⟨v, hv, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hut).1 h1
    obtain ⟨r, hrd⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open (isOpen_Ioo (a := u) (b := min v t))
      (nonempty_Ioo.2 (lt_min hv hut))
    exact ⟨_, .inr ⟨⟨r, rfl⟩, hu.1.trans hrd.1.le, (hrd.2.trans_le (min_le_right _ _)).le⟩, hsub ⟨hrd.1, hrd.2.trans_le (min_le_left _ _)⟩⟩


theorem Good.meets_iff (h : Good y) {s t : ℝ≥0} (hst : s ≤ t) : y ∈ Meets s t ↔ (infSet y ∩ Icc s t).Nonempty := by
  constructor
  · intro hy
    obtain ⟨u, hu, hm⟩ := h.attains hst
    have hle : ∀ r ≤ s, y u ≤ y r := by
      intro r hr
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨q, hq, hqu⟩ := h.exists_times (s := 0) (t := s) ⟨zero_le, hr⟩ hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hqu)
      obtain ⟨r', hr', h1⟩ := hy q hq n
      linarith [hm r' (times_sub hst hr')]
    refine ⟨u, (h.mem_iff _).2 fun r hr => ?_, hu⟩
    rcases le_total r s with h1 | h1
    · exact hle r h1
    · exact hm r ⟨h1, hr.trans hu.2⟩
  · rintro ⟨u, hu, hust⟩ r hr n
    have h1 := (h.mem_iff _).1 hu r ((times_sub zero_le hr).2.trans hust.1)
    have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact h.exists_times hust (by linarith)


theorem Good.next_eq (h : Good y) (hb : ¬ BddAbove (infSet y)) : next (infSet y) = nxt y := by
  funext t
  have hne : (infSet y ∩ Ici t).Nonempty := by
    obtain ⟨u, hu, htu⟩ := not_bddAbove_iff.1 hb t
    exact ⟨u, hu, htu.le⟩
  have hmem : next (infSet y) t ∈ infSet y ∩ Ici t := (h.isClosed.inter isClosed_Ici).csInf_mem hne (OrderBot.bddBelow _)
  unfold nxt
  suffices hs : (⨅ n : ℕ, if t ≤ TopologicalSpace.denseSeq ℝ≥0 n ∧ y ∈ Meets t (TopologicalSpace.denseSeq ℝ≥0 n) then
    (TopologicalSpace.denseSeq ℝ≥0 n : ℝ≥0∞) else ⊤) = (next (infSet y) t : ℝ≥0∞) by rw [hs, ENNReal.toNNReal_coe]
  refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_iInf fun n => ?_)
  · obtain ⟨c', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
    rw [ENNReal.coe_lt_coe] at h1
    obtain ⟨n, hn1, hn2⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open (isOpen_Ioo (a := next (infSet y) t) (b := c'))
      (nonempty_Ioo.2 h1)
    have h3 : t ≤ TopologicalSpace.denseSeq ℝ≥0 n := le_trans hmem.2 hn1.le
    refine lt_of_le_of_lt (iInf_le _ n) ?_
    rw [ite_eq_left ⟨h3, (h.meets_iff h3).2 ⟨_, hmem.1, hmem.2, hn1.le⟩⟩]
    exact lt_trans (ENNReal.coe_lt_coe.2 hn2) h2
  · split_ifs with hn
    · obtain ⟨u, hu, hu2⟩ := (h.meets_iff hn.1).1 hn.2
      have h1 : next (infSet y) t ≤ u := csInf_le (OrderBot.bddBelow _) ⟨hu, hu2.1⟩
      exact ENNReal.coe_le_coe.2 (h1.trans hu2.2)
    · exact le_top


#print axioms Good.next_eq
end CriticalFK.P32.RecordPath
