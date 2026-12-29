import CriticalFK.P1787Times

/-! P1787: a sweep of a named caller repeats, in the limit, the increments of the route between its two times. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1787
open S08 I01 P1153 P1159 P1163 P560 P1695 P1694

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {e a : S12.Address} {v : S12.PrimaryNode} {val : MosaicTime → ℝ≥0} {n : ℕ} {y z : MosaicTime}

/-- The duration of a sweep. -/
theorem sweep_time (S : Spot c P x m t C e a v) (T : Times c P x m e val) (hn : (reqs c)[n]? = some (.sweep e y z)) :
    val y < val z ∧ ((val z - val y : ℝ≥0) : ℝ) = C.1.2.1 (sweepRank (reqs c) n) := by
  have h1 : Tendsto (fun j => (finiteScales c (x j) (P j) (m j)).2.1 (sweepRank (reqs c) n)) atTop (𝓝 (C.1.2.1 (sweepRank (reqs c) n))) :=
    tendsto_pi_nhds.1 S.run.run.cut.fst_nhds.snd_nhds.fst_nhds _
  have h2 : Tendsto (fun j => (finiteScales c (x j) (P j) (m j)).2.1 (sweepRank (reqs c) n)) atTop (𝓝 ((val z : ℝ) - val y)) := by
    refine ((T z (uses_right hn)).sub (T y (uses_left hn))).congr fun j => ?_
    rw [P1693.elapsed_eq hn, Nat.cast_sub (sweep_lt (S.run.run.real j) hn).1.le, sub_div]
  have h3 := tendsto_nhds_unique h1 h2
  obtain ⟨δ, hδ, hL⟩ := S.run.run.long
  have h4 : δ ≤ C.1.2.1 (sweepRank (reqs c) n) := ge_of_tendsto h1 (hL.mono fun j hj => hj.1 _ (P1696.sweepRank_lt hn rfl))
  have h5 : val y < val z := NNReal.coe_lt_coe.1 (by linarith)
  exact ⟨h5, by rw [NNReal.coe_sub h5.le, h3]⟩

/-- The path of the sweep at one size. -/
theorem sweep_value (S : Spot c P x m t C e a v) (hn : (reqs c)[n]? = some (.sweep e y z)) (r : ℝ≥0) : ∀ᶠ j in atTop,
    (finiteScales c (x j) (P j) (m j)).2.2 (sweepRank (reqs c) n) r =
      vec (P j) (sides x a j (at_ c P x m e y j + min ⌊r / P163.clockMesh (P j)⌋₊ (at_ c P x m e z j - at_ c P x m e y j))) -
        vec (P j) (sides x a j (at_ c P x m e y j)) := by
  obtain ⟨H, g, -⟩ := S.run.run.base
  filter_upwards [S.spot, P1374.call_ev g (a := a) (v := v) S.node] with j h1 ⟨d, hd⟩
  have hd : finiteCaller (x j) a = some d := hd
  have htr : requestTrace (x j) a = callerTrace (x j).2.1 d := by unfold requestTrace; rw [hd]; rfl
  obtain ⟨h2, h3⟩ := sweep_lt (S.run.run.real j) hn
  rw [P1374.trace_same h1, htr] at h3
  have h4 : at_ c P x m e y j + (at_ c P x m e z j - at_ c P x m e y j) ≤ (callerTrace (x j).2.1 d).length := by
    rw [Nat.add_sub_cancel' h2.le]; exact h3
  rw [sweep_word j hn h1, htr]
  simp only [sides, hd]
  exact word_path (x j).2.1 d h4 (S.run.run.big j) r

/-- **The increments of the route inside of a sweep.** -/
theorem sweep_inside (S : Spot c P x m t C e a v) (T : Times c P x m e val) (hn : (reqs c)[n]? = some (.sweep e y z)) {w : ℝ≥0}
    (hw : val y + w < val z) : path v (val y + w) = path v (val y) + C.1.2.2 (sweepRank (reqs c) n) w := by
  have hW : Tendsto (fun j => (finiteScales c (x j) (P j) (m j)).2.2 (sweepRank (reqs c) n)) atTop (𝓝 (C.1.2.2 (sweepRank (reqs c) n))) :=
    tendsto_pi_nhds.1 S.run.run.cut.fst_nhds.snd_nhds.snd_nhds _
  have hT := clock S
  have hB : {r | G (path v) (val y + r) ≠ 0}.Countable := (P1291.jump_times (path v)).preimage (add_right_injective (val y))
  have hwu : w < val z - val y := lt_tsub_iff_left.2 hw
  have key := right_value hW hB hwu ((right_shift (path v) (val y) w).sub_const (path v (val y))) fun r h1 h2 h3 => by
    have h4 : G (path v) (val y + r) = 0 := by simpa using h3
    have h5 := shift_lim S.run.run.big hT (T y (uses_left hn)) r
    refine ((quiet_lim S h4 h5).sub (begin_lim S T (uses_left hn) (sweep_begins (S.run.run.real 0) hn).1)).congr' ?_
    have h6 : (((val y + r : ℝ≥0)) : ℝ) < val z := NNReal.coe_lt_coe.2 (lt_tsub_iff_left.1 h2)
    filter_upwards [sweep_value S hn r, steps_lt hT h5 (T z (uses_right hn)) h6] with j h7 h8
    rw [h7, min_eq_left (Nat.le_sub_of_add_le' h8.le)]
  rw [key]; abel

/-- **The left limit of the route at the end of a sweep.** -/
theorem sweep_end (S : Spot c P x m t C e a v) (T : Times c P x m e val) (hn : (reqs c)[n]? = some (.sweep e y z)) :
    Tendsto (path v) (𝓝[<] (val z)) (𝓝 (path v (val y) + C.1.2.2 (sweepRank (reqs c) n) (val z - val y))) := by
  have hW : Tendsto (fun j => (finiteScales c (x j) (P j) (m j)).2.2 (sweepRank (reqs c) n)) atTop (𝓝 (C.1.2.2 (sweepRank (reqs c) n))) :=
    tendsto_pi_nhds.1 S.run.run.cut.fst_nhds.snd_nhds.snd_nhds _
  have hT := clock S
  have hlt := (sweep_time S T hn).1
  obtain ⟨b1, b2⟩ := sweep_begins (S.run.run.real 0) hn
  have key := right_value hW countable_empty (lt_add_one (val z - val y))
    (tendsto_const_nhds (x := Function.leftLim (fun s => path v s) (val z) - path v (val y))) fun r h1 _ _ => by
    have h5 := shift_lim S.run.run.big hT (T y (uses_left hn)) r
    refine ((end_lim S T (uses_right hn) b2).sub (begin_lim S T (uses_left hn) b1)).congr' ?_
    have h6 : (val z : ℝ) < ((val y + r : ℝ≥0) : ℝ) := NNReal.coe_lt_coe.2 ((tsub_lt_iff_left hlt.le).1 h1)
    filter_upwards [sweep_value S hn r, steps_lt hT (T z (uses_right hn)) h5 h6] with j h7 h8
    have h9 := (sweep_lt (S.run.run.real j) hn).1
    rw [h7, min_eq_right (Nat.sub_le_iff_le_add'.2 h8.le), Nat.add_sub_cancel' h9.le]
  rw [key, add_sub_cancel]
  exact left_tendsto (path v) (val z)

/-- Different sweeps have different windows. -/
theorem sweeps_apart (S : Spot c P x m t C e a v) (T : Times c P x m e val) {n' : ℕ} {y' z' : MosaicTime}
    (hn : (reqs c)[n]? = some (.sweep e y z)) (hn' : (reqs c)[n']? = some (.sweep e y' z')) (h1 : val y < val z') (h2 : val y' < val z) :
    n = n' := by
  by_contra hne
  have hT := clock S
  obtain ⟨j, h3, h4⟩ := ((steps_lt hT (T y (uses_left hn)) (T z' (uses_right hn')) (NNReal.coe_lt_coe.2 h1)).and
    (steps_lt hT (T y' (uses_left hn')) (T z (uses_right hn)) (NNReal.coe_lt_coe.2 h2))).exists
  rcases apart_sweeps (S.run.run.real j) hn hn' hne with h | h <;> omega

theorem sweep_stop (S : Spot c P x m t C e a v) (T : Times c P x m e val) {i : ℕ} {s : MosaicTime} (hn : (reqs c)[n]? = some (.sweep e y z))
    (hi : (reqs c)[i]? = some (.terminal e s)) : val z ≤ val s :=
  steps_le (clock S) (T z (uses_right hn)) (T s (.inr (.inr (List.mem_of_getElem? hi))))
    (Eventually.of_forall fun j => apart_terminal (S.run.run.real j) hn hi).frequently

end CriticalFK.P1787
#print axioms CriticalFK.P1787.sweep_inside
#print axioms CriticalFK.P1787.sweep_end
#print axioms CriticalFK.P1787.sweeps_apart
