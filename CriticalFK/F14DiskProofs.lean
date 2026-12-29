import CriticalFK.F14DiskDefinitions
import CriticalFK.F14Words

namespace CriticalFK.F14

theorem local_volume (d : DiskCode) :
    d.detached.volume + d.retained.volume + d.localVolume = d.volume := by
  cases d with
  | point => rfl
  | bridge a b =>
    simp only [DiskCode.detached, DiskCode.retained, DiskCode.localVolume,
      DiskCode.volume]
    split_ifs <;> simp [Nat.add_comm]
  | ring p side runs inner outer =>
    simp only [DiskCode.detached, DiskCode.retained, DiskCode.localVolume,
      DiskCode.volume]
    omega

theorem retained_wf (d : DiskCode) (hd : d.WellFormed) :
    d.retained.WellFormed := by
  cases d with
  | point => trivial
  | bridge a b =>
    simp only [DiskCode.retained]
    split_ifs
    · exact hd.2
    · exact hd.1
  | ring p side runs inner outer => exact hd.2.2.2.2.2

theorem detached_wf (d : DiskCode) (hd : d.WellFormed) :
    d.detached.WellFormed := by
  cases d with
  | point => trivial
  | bridge a b =>
    simp only [DiskCode.detached]
    split_ifs
    · exact hd.1
    · exact hd.2
  | ring p side runs inner outer => exact hd.2.2.2.2.1

theorem retained_perimeter (d : DiskCode) (hd : d.WellFormed) :
    d.retained.perimeter = d.step.next d.perimeter := by
  cases d with
  | point => rfl
  | bridge a b =>
    simp only [DiskCode.retained, DiskCode.step, DiskCode.perimeter]
    split_ifs <;> simp only [Step.next] <;> omega
  | ring p side runs inner outer =>
    simp only [DiskCode.retained, DiskCode.step, DiskCode.perimeter, Step.next]
    have he := hd.2.2.2.1
    omega

theorem detached_perimeter (d : DiskCode) (hd : d.WellFormed) :
    d.detached.perimeter = d.step.child := by
  cases d with
  | point => rfl
  | bridge a b =>
    simp only [DiskCode.detached, DiskCode.step]
    split_ifs <;> rfl
  | ring p side runs inner outer => exact hd.2.2.1

theorem step_valid (d : DiskCode) (hd : d.WellFormed) (hn : d ≠ .point) :
    d.step.Valid d.perimeter := by
  cases d with
  | point => exact (hn rfl).elim
  | bridge a b =>
    simp only [DiskCode.step, DiskCode.perimeter]
    split_ifs with h
    · simp [Step.Valid]; omega
    · simp [Step.Valid]; omega
  | ring p side runs inner outer =>
    change 0 < runs.length ∧ 2 ≤ p + runs.length
    exact ⟨hd.2.1, by have he := hd.2.2.2.1; omega⟩

theorem segment_volume (p t : ℕ) (d : DiskCode) :
    ((runSegment p t d).fillings.map DiskCode.volume).sum +
      (runSegment p t d).exposed = d.volume := by
  induction t generalizing d with
  | zero => simp [runSegment]
  | succ t ih =>
    simp only [runSegment]
    split_ifs with h
    · simp only [SegmentOutput.prepend, List.map_cons, List.sum_cons]
      have hh := ih d.retained
      have hv := local_volume d
      omega
    · simp

theorem segment_from (p t : ℕ) (d : DiskCode)
    (hp : 0 < p) (hd : d.WellFormed) :
    IsSegmentFrom p t d.perimeter (runSegment p t d).word := by
  induction t generalizing d with
  | zero => rfl
  | succ t ih =>
    simp only [runSegment]
    split_ifs with h
    · simp only [SegmentOutput.prepend, IsSegmentFrom]
      refine ⟨h.1, step_valid d hd h.2, ?_⟩
      rw [← retained_perimeter d hd]
      exact ih d.retained (retained_wf d hd)
    · simp only [IsSegmentFrom]
      intro hb
      apply h
      refine ⟨hb, ?_⟩
      intro he
      subst d
      simp only [DiskCode.perimeter, InBand] at hb
      omega

theorem run_segment_valid (p t : ℕ) (d : DiskCode)
    (hd : d.WellFormed) (hper : d.perimeter = p) (hp : 0 < p) (ht : 0 < t) :
    IsSegment p t (runSegment p t d).word := by
  refine ⟨hp, ht, ?_⟩
  rw [← hper]
  exact segment_from d.perimeter t d (hper ▸ hp) hd

theorem run_segment_children (p t : ℕ) (d : DiskCode) (hd : d.WellFormed) :
    (runSegment p t d).fillings.map DiskCode.perimeter =
      children d.perimeter (runSegment p t d).word := by
  induction t generalizing d with
  | zero => rfl
  | succ t ih =>
    simp only [runSegment]
    split_ifs with h
    · simp only [SegmentOutput.prepend, List.map_cons, children]
      rw [ih d.retained (retained_wf d hd), retained_perimeter d hd,
        detached_perimeter d hd]
    · rfl

theorem run_segment_fillings (p t : ℕ) (d : DiskCode) (hd : d.WellFormed) :
    ∀ e ∈ (runSegment p t d).fillings, e.WellFormed := by
  induction t generalizing d with
  | zero => simpa [runSegment] using hd
  | succ t ih =>
    simp only [runSegment]
    split_ifs with h
    · intro e he
      simp only [SegmentOutput.prepend, List.mem_cons] at he
      rcases he with rfl | he
      · exact detached_wf d hd
      · exact ih d.retained (retained_wf d hd) e he
    · simpa using hd

private theorem nodes_decrease (d : DiskCode) (hn : d ≠ .point) :
    d.detached.nodes < d.nodes ∧ d.retained.nodes < d.nodes := by
  cases d with
  | point => exact (hn rfl).elim
  | bridge a b =>
    simp only [DiskCode.detached, DiskCode.retained, DiskCode.nodes]
    split_ifs <;> omega
  | ring p side runs inner outer =>
    simp only [DiskCode.detached, DiskCode.retained, DiskCode.nodes]
    omega

private theorem filling_nodes_le (p t : ℕ) (d : DiskCode) :
    ∀ e ∈ (runSegment p t d).fillings, e.nodes ≤ d.nodes := by
  induction t generalizing d with
  | zero => simp [runSegment]
  | succ t ih =>
    simp only [runSegment]
    split_ifs with h
    · intro e he
      simp only [SegmentOutput.prepend, List.mem_cons] at he
      rcases he with rfl | he
      · exact (nodes_decrease d h.2).1.le
      · exact (ih d.retained e he).trans (nodes_decrease d h.2).2.le
    · simp

theorem segment_child_nodes_lt (p t : ℕ) (d : DiskCode)
    (hper : d.perimeter = p) (hp : 0 < p) (ht : 0 < t) :
    ∀ e ∈ (runSegment p t d).fillings, e.nodes < d.nodes := by
  cases t with
  | zero => omega
  | succ t =>
    have hn : d ≠ .point := by intro h; subst d; simp [DiskCode.perimeter] at hper; omega
    have hb : InBand p d.perimeter := by rw [hper]; exact ⟨by omega, by omega⟩
    rw [runSegment, if_pos (show InBand p d.perimeter ∧ d ≠ .point from ⟨hb, hn⟩)]
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact (nodes_decrease d hn).1
    · exact (filling_nodes_le p t d.retained e he).trans_lt (nodes_decrease d hn).2

theorem disk_nodes_volume (d : DiskCode) (hd : d.WellFormed) :
    d.volume + d.perimeter = 2 * d.nodes := by
  induction d with
  | point => rfl
  | bridge a b ia ib =>
    have ha := ia hd.1
    have hb := ib hd.2
    simp only [DiskCode.volume, DiskCode.perimeter, DiskCode.nodes]
    omega
  | ring p side runs a b ia ib =>
    obtain ⟨hp, hk, hpa, hpb, ha, hb⟩ := hd
    have hia := ia ha
    have hib := ib hb
    simp only [DiskCode.volume, DiskCode.perimeter, DiskCode.nodes]
    omega

end CriticalFK.F14
