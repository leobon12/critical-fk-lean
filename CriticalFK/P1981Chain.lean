import CriticalFK.P1981Pure
import CriticalFK.P1648Source

/-! P1981. Labels which are created by one operation, seen from every caller: arcs at the first state of a reader or on the rim of a disk which is
kept whole, or no common label (`SeenBy`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1981
open I01 S08 P799 P961 P965 P1645 P872 P865 P1893
open P1647
open P1514 (birthStep birth_data)
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P873 (child)

variable {ch : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {n n' : S12.Address} {S : ℕ → List (ℕ × ℕ)}

/-- No label is on the boundary of `n'` at the time `t'`. -/
def Apart (ch : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (S : ℕ → List (ℕ × ℕ)) (n' : S12.Address) (t' : MosaicTime) : Prop :=
  ∀ᶠ j in atTop, ∀ y, mosaicState (X j) n' (stp ch Q M X n' t' j) = some y → ∀ v ∈ Lb (S j), v ∉ y.disk.boundary

/-- What a consumer sees which begins at the cut `t'`: nothing, or arcs at its first state, or arcs on the rim of a disk which is kept whole. -/
def SeenBy (ch : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (S : ℕ → List (ℕ × ℕ)) (n' : S12.Address) (t' : MosaicTime) : Prop :=
  Apart ch Q M X S n' t' ∨ (readsTarget ch n' ∧ Anch ch Q M X S n' t') ∨ (¬ readsTarget ch n' ∧ RimOK ch Q M X S n' ∧ Pure X S n')

/-- From the rim of a caller at or above the consumer. -/
theorem of_rim (E : Env ch Q M X) {b : S12.Address} (R : RimOK ch Q M X S b) (B : Pure X S b) (hu : Under b n') (hn' : n' ∈ callers ch) {t' : MosaicTime}
    (ht' : IsCut ch.key.requests n' t') : SeenBy ch Q M X S n' t' := by
  have R' := R.down E hu hn'
  by_cases hr : readsTarget ch n'
  · refine .inr (.inl ⟨hr, (R'.anch E hr).move E ht' ?_⟩)
    rcases order E hn' (t := .start) (u := t') .start ht' with k | k | k
    · exact .inl k
    · exact .inr k
    · exact (Nat.not_lt_zero _ (k 0)).elim
  · exact .inr (.inr ⟨hr, R', B.down E hu R hn'⟩)

/-- **Labels which are new at the end of a sweep or a jump.** -/
theorem later_seen (E : Env ch Q M X) {i : ℕ} {t u : MosaicTime} (hm : P1986.Move ch n i t u) (A : Anch ch Q M X S n u)
    (mem : ∀ᶠ j in atTop, ∀ z w, mosaicState (X j) n (stp ch Q M X n t j) = some z → mosaicState (X j) n (stp ch Q M X n u j) = some w →
      ∀ v ∈ Lb (S j), v ∈ w.disk.boundary ∧ v ∉ z.disk.boundary)
    (hn' : n' ∈ callers ch) {t' : MosaicTime} (ht' : IsCut ch.key.requests n' t') : SeenBy ch Q M X S n' t' := by
  have rd := A.rd
  have hn := reads_mem rd
  obtain ⟨ct, cu⟩ := hm.cuts
  have lt : ∀ j, stp ch Q M X n t j < stp ch Q M X n u j := fun j => (P1986.move_lt (E.draft j) hm).1
  by_cases e1 : n' = n
  · subst e1
    rcases order E hn ht' cu with k | k | k
    · refine .inl ?_
      filter_upwards [mem] with j h1 y hy v hv hb
      obtain ⟨c, z, hc, h0, hz⟩ := live E rd ct j
      obtain ⟨-, w, -, -, hw⟩ := live E rd cu j
      obtain ⟨h2, h3⟩ := h1 z w hz hw v hv
      refine h3 (none_above (E.draft j) hn rd hc hz hw (lt j).le hy (.inl ⟨rfl, ?_⟩) h2 hb)
      exact (P1986.cut_out (E.draft j) hm ht').resolve_right (not_le.2 (k j))
    · exact .inr (.inl ⟨rd, A.move E ht' (.inr fun j => (k j).symm)⟩)
    · exact .inr (.inl ⟨rd, A.move E ht' (.inl k)⟩)
  by_cases e2 : ∃ s, Under (child n s) n'
  · obtain ⟨s, hu⟩ := e2
    have hs := P1983.up_mem hu hn'
    obtain ⟨i', r', K⟩ := kid E hs
    have hc : IsCut ch.key.requests n (.beforeJump i') := .before (K 0).get (K 0).addr (K 0).jump
    refine of_rim E (b := child n s) ?_ (.later E hm rd mem s) hu hn' ht'
    rcases order E hn cu hc with k | k | k
    · exact (A.move E hc (.inl k)).kid E hs K
    · exact (A.move E hc (.inr k)).kid E hs K
    · refine .none hs ?_
      filter_upwards [mem] with j h1
      obtain ⟨c, z, h2, h0, hz⟩ := live E rd ct j
      obtain ⟨-, w, -, -, hw⟩ := live E rd cu j
      obtain ⟨c', h7⟩ := caller (E.draft j) hs
      refine ⟨c', h7, fun d hd hm => ?_⟩
      obtain ⟨e, c1, -, -, -, k1, k2, -⟩ := birth_data h7
      rw [← nameDarts_eq h7, k1] at hd
      obtain ⟨d', hd', h9⟩ := slot_of (h1 z w hz hw _ hm).1
      obtain rfl := P656.sideNumber_injective h9
      have h6 : birthStep (X j) n s < stp ch Q M X n u j := (K j).step ▸ k j
      exact Set.disjoint_left.mp (at_st h2 h6) (k2 hd) ⟨w, hw, hd'⟩
  · refine .inl ?_
    filter_upwards [mem] with j h1 y hy v hv hb
    obtain ⟨c, z, hc, h0, hz⟩ := live E rd ct j
    obtain ⟨-, w, -, -, hw⟩ := live E rd cu j
    obtain ⟨h2, h3⟩ := h1 z w hz hw v hv
    obtain ⟨c', hc'⟩ := caller (E.draft j) hn'
    rcases nest (E.draft j) hn hn' with k | k | k | k
    · exact e1 k.symm
    · exact e2 k
    · refine h3 (none_above (E.draft j) hn ?_ hc hz hw (lt j).le hy (.inr k) h2 hb)
      obtain ⟨s, hu⟩ := k
      exact kid_reads (E.draft j) (P1983.up_mem hu hn)
    · obtain ⟨d, hd, e⟩ := mem_name hc hw h2
      obtain ⟨d', hd', e'⟩ := mem_name hc' hy hb
      obtain rfl := P656.sideNumber_injective (e.trans e'.symm)
      exact Set.disjoint_left.mp k hd hd'

section sweep
variable (E : Env ch Q M X) {i0 : ℕ} {t u : MosaicTime} (hi : (requests ch)[i0]? = some (.sweep n t u))
include E hi

/-- The states at the two ends of the sweep. -/
theorem sweep_states : ∀ᶠ j in atTop, ∃ c z w, mosaicCaller (X j) n = some c ∧ 0 < (mosaicTrace (X j) n).length ∧
    mosaicState (X j) n (stp ch Q M X n t j) = some z ∧ mosaicState (X j) n (stp ch Q M X n u j) = some w ∧
    stp ch Q M X n t j < stp ch Q M X n u j := .of_forall fun j => by
  have hm := List.mem_of_getElem? hi
  obtain ⟨c, z, h1, h2, h3⟩ := live E (reads_sweep hi) (.sweep_first hm) j
  obtain ⟨-, w, -, -, h4⟩ := live E (reads_sweep hi) (.sweep_last hm) j
  exact ⟨c, z, w, h1, h2, h3, h4, (P1986.move_lt (E.draft j) (.sweep hi)).1⟩

/-- **The labels created by the sweep are anchored at its end.** -/
theorem sweep_anch (s0 : F14.Side) : Anch ch Q M X (fun j => newLabels (X j) (Q j) ch.key.requests (M j) n t u s0) n u := by
  have rd : readsTarget ch n := reads_sweep hi
  have C := cls E (reads_mem rd)
  have hm := List.mem_of_getElem? hi
  have ct : IsCut ch.key.requests n t := .sweep_first hm
  have cu : IsCut ch.key.requests n u := .sweep_last hm
  have G := sweep_states E hi
  refine ⟨rd, cu, ?_, fun s => ⟨-1, .inr rfl, ?_⟩, fun σ y hσ hy => ?_, fun σ y hσ hy => ?_⟩
  · filter_upwards [G] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩
    exact ⟨w, h4, (sweep_side h1 h2 h5.le h3 h4 s0 (newLabels_eq h3 h4)).1⟩
  · by_cases hs : s = s0
    · subst hs
      refine .one (seen_low rd ct cu s) (seen_len rd cu s) (seen_len rd cu s) ?_
      filter_upwards [G] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ k d
      rw [AtS.iff h4, (sweep_side h1 h2 h5.le h3 h4 s (newLabels_eq h3 h4)).2.1]
      simp only [true_and]
    · refine .none ?_
      filter_upwards [G] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ k d
      rw [AtS.iff h4, (sweep_side h1 h2 h5.le h3 h4 s0 (newLabels_eq h3 h4)).2.1]
      exact fun h => hs h.1
  · obtain ⟨a, ha⟩ := E.firm.tops n rd t u .left ct cu
    obtain ⟨b, hb⟩ := E.firm.tops n rd t u .right ct cu
    have key : ∀ᶠ j in atTop, ∃ w, mosaicState (X j) n (stp ch Q M X n u j) = some w ∧
        ∀ d, Has (newLabels (X j) (Q j) ch.key.requests (M j) n t u s0) w.frame.active d ↔ d = 0 ∧ ¬ (a ∨ b) := by
      filter_upwards [G, ha, hb] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ ha hb
      refine ⟨w, h4, fun d => ?_⟩
      rw [(sweep_side h1 h2 h5.le h3 h4 s0 (newLabels_eq h3 h4)).2.2.1, ← ha, ← hb]
      refine and_congr_right fun _ => not_congr ⟨fun hm => ?_, ?_⟩
      · obtain ⟨s, hs⟩ := top_old h1 h2 h5 h3 h4 hm
        cases s with
        | left => exact .inl ⟨z, w, h3, h4, hs⟩
        | right => exact .inr ⟨z, w, h3, h4, hs⟩
      · have : ∀ s, OldTop (X j) (Q j) ch.key.requests (M j) n t u s → w.frame.active ∈ z.disk.boundary := by
          rintro s ⟨z', w', k1, k2, k3⟩
          cases h3.symm.trans k1; cases h4.symm.trans k2
          exact (mem_boundary (valid_state h1 h2 h3)).2 (.inr (.inr ⟨s, _, k3⟩))
        rintro (h | h) <;> exact this _ h
    by_cases h0 : a ∨ b
    · refine .none ?_
      filter_upwards [key] with j ⟨w, h4, h5⟩ d b' h6
      rw [AtS.iff h4, h5] at h6
      exact h6.1.2 h0
    · refine .one (C.const 0) (C.const 1) hy ?_
      filter_upwards [key] with j ⟨w, h4, h5⟩ d b'
      rw [AtS.iff h4, h5]
      constructor
      · rintro ⟨⟨rfl, -⟩, rfl⟩; exact ⟨le_rfl, one_pos, by ring⟩
      · rintro ⟨h6, h7, h8⟩
        obtain rfl : d = 0 := by omega
        exact ⟨⟨rfl, h0⟩, by rw [h8]; ring⟩
  · refine .none ?_
    filter_upwards [G] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ d b
    rw [AtS.iff h4]
    exact fun h => (sweep_side h1 h2 h5.le h3 h4 s0 (newLabels_eq h3 h4)).2.2.2 d h.1

/-- **The labels of the sweep**, seen from every consumer. -/
theorem sweep_seen (s0 : F14.Side) (hn' : n' ∈ callers ch) {t' : MosaicTime} (ht' : IsCut ch.key.requests n' t') :
    SeenBy ch Q M X (fun j => newLabels (X j) (Q j) ch.key.requests (M j) n t u s0) n' t' := by
  refine later_seen E (.sweep hi) (sweep_anch E hi s0) ?_ hn' ht'
  filter_upwards [sweep_states E hi] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ z' w' hz' hw' v hv
  cases h3.symm.trans hz'; cases h4.symm.trans hw'
  rw [newLabels_eq h3 h4] at hv
  obtain ⟨⟨v, d⟩, h6, rfl⟩ := List.mem_map.1 hv
  obtain ⟨h7, h8⟩ := List.mem_filter.1 h6
  refine ⟨(mem_boundary (valid_state h1 h2 h4)).2 ?_, by simpa using h8⟩
  rcases mem_sideLabels.1 h7 with ⟨-, h9⟩ | ⟨k, -, h9⟩
  · exact .inl h9
  · exact .inr (.inr ⟨s0, k, h9⟩)
end sweep

end CriticalFK.P1981
