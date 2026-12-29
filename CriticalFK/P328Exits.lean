import CriticalFK.S15StatementsClocks

/-! P328, part 1: first exits of a continuous path (`S15.U8_5_clock_exits`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P328
open CriticalFK.S15

theorem timeClamp_of_mem {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) : timeClamp t = ⟨t, h⟩ := by
  apply Subtype.ext
  simp [timeClamp, min_eq_right h.2, max_eq_right h.1]

theorem continuous_timeClamp : Continuous timeClamp :=
  Continuous.subtype_mk (by fun_prop) _

theorem continuous_pathAt (γ : Curve ℂ) : Continuous (pathAt γ) :=
  γ.continuous.comp continuous_timeClamp

theorem firstExit_spec (γ : Curve ℂ) {s a : ℝ} (hs : 0 < s) (ha : a ≤ 1) :
    a ≤ firstExit γ s a ∧ firstExit γ s a ≤ 1 ∧ (a < 1 → a < firstExit γ s a) ∧
    (∀ t ∈ Ico a (firstExit γ s a), dist (pathAt γ a) (pathAt γ t) < s) ∧
    (firstExit γ s a < 1 → s ≤ dist (pathAt γ a) (pathAt γ (firstExit γ s a))) := by
  unfold firstExit
  split_ifs with h
  · set S : Set ℝ := {t : ℝ | t ∈ Icc a 1 ∧ s ≤ dist (pathAt γ a) (pathAt γ t)} with hS
    have hne : S.Nonempty := by obtain ⟨t, h1, h2⟩ := h; exact ⟨t, h1, h2⟩
    have hbdd : BddBelow S := ⟨a, fun t ht => ht.1.1⟩
    have hcl : IsClosed S := isClosed_Icc.inter
      (isClosed_le continuous_const (continuous_const.dist (continuous_pathAt γ)))
    have hm : sInf S ∈ S := hcl.csInf_mem hne hbdd
    have hne' : a ≠ sInf S := by
      intro he
      have h2 := hm.2
      rw [← he, dist_self] at h2
      linarith
    refine ⟨hm.1.1, hm.1.2, fun _ => lt_of_le_of_ne hm.1.1 hne', ?_, fun _ => hm.2⟩
    intro t ht
    by_contra hc
    exact absurd (csInf_le hbdd (show t ∈ S from ⟨⟨ht.1, ht.2.le.trans hm.1.2⟩, not_lt.1 hc⟩))
      (not_le.2 ht.2)
  · refine ⟨ha, le_rfl, id, ?_, fun h1 => absurd h1 (lt_irrefl _)⟩
    intro t ht
    by_contra hc
    exact h ⟨t, ⟨ht.1, ht.2.le⟩, not_lt.1 hc⟩

theorem firstExit_near (γ : Curve ℂ) {s a : ℝ} (hs : 0 < s) (ha : a < 1) {t : ℝ}
    (ht : t ∈ Icc a (firstExit γ s a)) : dist (pathAt γ a) (pathAt γ t) ≤ s := by
  obtain ⟨-, -, h3, h4, -⟩ := firstExit_spec γ hs ha.le
  have hcl : IsClosed {t | dist (pathAt γ a) (pathAt γ t) ≤ s} :=
    isClosed_le (continuous_const.dist (continuous_pathAt γ)) continuous_const
  have := closure_minimal (fun t ht => (h4 t ht).le) hcl
  rw [closure_Ico (h3 ha).ne] at this
  exact this ht

theorem greedy_mem (γ : Curve ℂ) {s : ℝ} (hs : 0 < s) (n : ℕ) :
    0 ≤ greedyTime γ s n ∧ greedyTime γ s n ≤ 1 := by
  induction n with
  | zero => simp [greedyTime]
  | succ n ih =>
    rw [greedyTime]
    split_ifs with h
    · have := firstExit_spec γ hs ih.2
      exact ⟨ih.1.trans this.1, this.2.1⟩
    · norm_num

theorem greedy_succ_lt (γ : Curve ℂ) {s : ℝ} (hs : 0 < s) {n : ℕ} (h : greedyTime γ s n < 1) :
    greedyTime γ s n < greedyTime γ s (n+1) := by
  rw [greedyTime, if_pos h]
  exact (firstExit_spec γ hs h.le).2.2.1 h

theorem greedy_near (γ : Curve ℂ) {s : ℝ} (hs : 0 < s) {n : ℕ} (h : greedyTime γ s n < 1) {t : ℝ}
    (ht : t ∈ Icc (greedyTime γ s n) (greedyTime γ s (n+1))) :
    dist (pathAt γ (greedyTime γ s n)) (pathAt γ t) ≤ s := by
  rw [greedyTime, if_pos h] at ht
  exact firstExit_near γ hs h ht

theorem greedy_far (γ : Curve ℂ) {s : ℝ} (hs : 0 < s) {n : ℕ} (h : greedyTime γ s (n+1) < 1) :
    s ≤ dist (pathAt γ (greedyTime γ s n)) (pathAt γ (greedyTime γ s (n+1))) := by
  rw [greedyTime] at h ⊢
  split_ifs at h ⊢ with h1
  · exact (firstExit_spec γ hs h1.le).2.2.2.2 h
  · exact absurd h (lt_irrefl _)

theorem greedy_mono (γ : Curve ℂ) {s : ℝ} (hs : 0 < s) : Monotone (greedyTime γ s) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rcases (greedy_mem γ hs n).2.lt_or_eq with h | h
  · exact (greedy_succ_lt γ hs h).le
  · rw [greedyTime, if_neg (by rw [h]; exact lt_irrefl _), h]

theorem greedy_ends (γ : Curve ℂ) {s : ℝ} (hs : 0 < s) : ∃ n, greedyTime γ s n = 1 := by
  by_contra hc
  push Not at hc
  have hlt : ∀ n, greedyTime γ s n < 1 := fun n => lt_of_le_of_ne (greedy_mem γ hs n).2 (hc n)
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0:ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      (continuous_pathAt γ).continuousOn) s hs
  have hstep : ∀ n, greedyTime γ s n + η ≤ greedyTime γ s (n+1) := by
    intro n
    by_contra h
    have h1 := greedy_succ_lt γ hs (hlt n)
    have := hu _ (greedy_mem γ hs n) _ (greedy_mem γ hs (n+1))
      (by rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]; linarith)
    exact absurd (greedy_far γ hs (hlt (n+1))) (not_le.2 this)
  have hall : ∀ n : ℕ, n * η ≤ greedyTime γ s n := by
    intro n
    induction n with
    | zero => simp [greedyTime]
    | succ n ih => push_cast; linarith [hstep n]
  obtain ⟨n, hn⟩ := exists_nat_gt (1/η)
  rw [div_lt_iff₀ hη] at hn
  linarith [hall n, hlt n]

theorem terminal_eq (γ : Curve ℂ) {s : ℝ} (hs : 0 < s) :
    greedyTime γ s (terminalExit γ s) = 1 := by
  rw [terminalExit, dif_pos (greedy_ends γ hs)]
  exact Nat.find_spec (greedy_ends γ hs)

theorem lt_terminal_iff (γ : Curve ℂ) {s : ℝ} (hs : 0 < s) (j : ℕ) :
    j < terminalExit γ s ↔ greedyTime γ s j < 1 := by
  constructor
  · intro h
    rw [terminalExit, dif_pos (greedy_ends γ hs)] at h
    exact lt_of_le_of_ne (greedy_mem γ hs j).2 (Nat.find_min _ h)
  · intro h
    by_contra hc
    have := greedy_mono γ hs (not_lt.1 hc)
    rw [terminal_eq γ hs] at this
    linarith

theorem mem_complete (γ : Curve ℂ) {s : ℝ} (hs : 0 < s) (j : ℕ) :
    j ∈ completeExits γ s ↔ j < terminalExit γ s ∧
      s ≤ dist (pathAt γ (greedyTime γ s j)) (pathAt γ (greedyTime γ s (j+1))) := by
  simp [completeExits, hs]

theorem mem_complete_of_succ (γ : Curve ℂ) {s : ℝ} (hs : 0 < s) {j : ℕ}
    (h : j + 1 < terminalExit γ s) : j ∈ completeExits γ s :=
  (mem_complete γ hs j).2 ⟨by omega, greedy_far γ hs ((lt_terminal_iff γ hs _).1 h)⟩

theorem complete_eq_range (γ : Curve ℂ) {s : ℝ} (hs : 0 < s) :
    ∃ m, completeExits γ s = Finset.range m ∧ m ≤ terminalExit γ s ∧
      terminalExit γ s ≤ m + 1 := by
  by_cases h : terminalExit γ s - 1 ∈ completeExits γ s
  · refine ⟨terminalExit γ s, ?_, le_rfl, by omega⟩
    ext j
    rw [Finset.mem_range]
    refine ⟨fun hj => ((mem_complete γ hs j).1 hj).1, fun hj => ?_⟩
    rcases Nat.lt_or_ge (j+1) (terminalExit γ s) with h1 | h1
    · exact mem_complete_of_succ γ hs h1
    · rwa [show j = terminalExit γ s - 1 by omega]
  · refine ⟨terminalExit γ s - 1, ?_, by omega, by omega⟩
    ext j
    rw [Finset.mem_range]
    refine ⟨fun hj => ?_, fun hj => mem_complete_of_succ γ hs (by omega)⟩
    have h1 := ((mem_complete γ hs j).1 hj).1
    have : j ≠ terminalExit γ s - 1 := fun h2 => h (h2 ▸ hj)
    omega

theorem card_bounds (γ : Curve ℂ) {s : ℝ} (hs : 0 < s) :
    (completeExits γ s).card ≤ terminalExit γ s ∧
    terminalExit γ s ≤ (completeExits γ s).card + 1 := by
  obtain ⟨m, h1, h2, h3⟩ := complete_eq_range γ hs
  rw [h1, Finset.card_range]
  exact ⟨h2, h3⟩

theorem card_le_exitCount (γ : Curve ℂ) {s : ℝ} (hs : 0 < s) :
    ((completeExits γ s).card : ℝ≥0∞) ≤ exitCount γ s := by
  obtain ⟨m, h1, h2, -⟩ := complete_eq_range γ hs
  rw [h1, Finset.card_range]
  let t : Fin (m+1) → Time := fun i => ⟨greedyTime γ s i, greedy_mem γ hs i⟩
  have ht : StrictMono t := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    exact greedy_succ_lt γ hs ((lt_terminal_iff γ hs _).1 (lt_of_lt_of_le i.2 h2))
  have hd : ∀ i : Fin m, s ≤ dist (γ (t i.castSucc)) (γ (t i.succ)) := by
    intro i
    have h := ((mem_complete γ hs i).1 (by rw [h1]; exact Finset.mem_range.2 i.2)).2
    rw [pathAt, pathAt, timeClamp_of_mem (greedy_mem γ hs _),
      timeClamp_of_mem (greedy_mem γ hs _)] at h
    exact h
  exact le_iSup₂_of_le m t (le_iSup₂_of_le ht hd le_rfl)

/-- `S15.U8_5_clock_exits`, no hypotheses. -/
theorem U8_5_clock_exits_of : S15.U8_5_clock_exits := fun γ _ hs =>
  ⟨greedy_ends γ hs, fun j => greedy_mem γ hs j,
    fun j hj => greedy_succ_lt γ hs ((lt_terminal_iff γ hs j).1 hj), card_le_exitCount γ hs⟩

end CriticalFK.P328
#print axioms CriticalFK.P328.U8_5_clock_exits_of
