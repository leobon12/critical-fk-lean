import CriticalFK.P1880Rank
import CriticalFK.P910Walk
import CriticalFK.P1153Child
import CriticalFK.P873Leaf
import CriticalFK.P1785Low

/-! P1880: at finite size the child number k of a caller has nearly the size of the jump of rank k of its route. -/
noncomputable section
open Set Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1880
open I01 S08 S48 P1153 P656
open P1294 (jumpSize)

variable {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (P : ℝ)

/-- Size of the jump of the route at step i, in the unit P (0 after the last step). -/
def rise (i : ℕ) : ℝ := |sum P (P661.callerSides x c) (i + 1) - sum P (P661.callerSides x c) i|

/-- The end of step i. -/
def tick (i : ℕ) : ℝ≥0 := ((i : ℝ≥0) + 1) * P163.clockMesh P

variable {x c P}

theorem tick_coe (hP : 1 < P) (i : ℕ) : (tick P i : ℝ) = (i + 1) / F05.peelingTime P := by
  have hT := P163.clock_pos hP
  have h : (P163.clockMesh P : ℝ) = 1 / F05.peelingTime P := Real.coe_toNNReal _ (by positivity)
  unfold tick
  rw [NNReal.coe_mul, h]; push_cast; ring

theorem tick_inj (hP : 1 < P) : Function.Injective (tick P) := fun i i' h => by
  have hm := P163.clockMesh_pos hP
  have h1 : (i : ℝ≥0) + 1 = i' + 1 := mul_right_cancel₀ hm.ne' h
  have h2 : (i : ℝ≥0) = i' := add_right_cancel h1
  exact_mod_cast h2

theorem rise_end {i : ℕ} (hi : (callerTrace x c).length ≤ i) : rise x c P i = 0 := by
  unfold rise sum; rw [sides_end x c hi, sub_self, abs_zero]

theorem step_side {b b' : SideLengths} {e : F14.Step} (h : lengthStep b e = some b') : b'.left = b.left ∨ b'.right = b.right := by
  cases e with
  | bridge s j => simp only [lengthStep] at h; split_ifs at h; cases h; cases s <;> simp [SideLengths.set]
  | face s runs => simp only [lengthStep] at h; split_ifs at h; cases h; cases s <;> simp [SideLengths.set]

/-- The norm of the jump at the end of step i. -/
theorem size_tick (hP : 1 < P) (i : ℕ) : jumpSize (callerPath x c P) (tick P i) = rise x c P i := by
  have h0 : jumpSize (callerPath x c P) (tick P i) = ‖P1790.vec P (P661.callerSides x c (i + 1)) - P1790.vec P (P661.callerSides x c i)‖ := by
    rw [← P1790.sides_leap hP _ (tick_coe hP i)]; rfl
  rw [h0]
  rcases lt_or_ge i (callerTrace x c).length with hi | hi
  · have h1 := step_side (sides_step x c (List.getElem?_eq_getElem hi))
    unfold rise sum
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, P1790.vec, Real.norm_eq_abs, sq_abs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases h1 with h1 | h1
    · rw [h1, sub_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
      congr 1; ring
    · rw [h1, sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
      congr 1; ring
  · rw [rise_end hi, sides_end x c hi, sub_self, norm_zero]

/-- Jumps are at the ends of steps. -/
theorem size_pos (hP : 1 < P) {τ : ℝ≥0} (h : jumpSize (callerPath x c P) τ ≠ 0) :
    ∃ i < (callerTrace x c).length, τ = tick P i := by
  have hm := P163.clockMesh_pos hP
  have key : ∃ i, τ = tick P i := by
    by_contra hno
    push Not at hno
    refine h ?_
    rcases eq_or_ne τ 0 with rfl | h0
    · exact P593.size_zero _
    have hτ : 0 < τ := pos_iff_ne_zero.2 h0
    set n := ⌊τ / P163.clockMesh P⌋₊ with hn
    have h1 : (n : ℝ≥0) * P163.clockMesh P < τ := by
      refine lt_of_le_of_ne ((le_div_iff₀ hm).1 (Nat.floor_le zero_le)) fun he => ?_
      rcases Nat.eq_zero_or_eq_succ_pred n with h2 | h2
      · rw [h2, Nat.cast_zero, zero_mul] at he; exact h0 he.symm
      · exact hno n.pred (by rw [← he, h2]; unfold tick; push_cast; simp)
    have h2 : Function.leftLim (fun r => callerPath x c P r) τ = callerPath x c P τ := by
      refine P1695.left_lim _ hτ (tendsto_const_nhds.congr' ?_)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h1), self_mem_nhdsWithin] with u hu hlt
      have h4 : ⌊u / P163.clockMesh P⌋₊ = n := by
        rw [Nat.floor_eq_iff zero_le]
        exact ⟨(le_div_iff₀ hm).2 (le_of_lt hu), ((div_lt_div_iff_of_pos_right hm).2 hlt).trans (Nat.lt_floor_add_one _)⟩
      rw [P661.callerPath_eq, P661.sidesPath_apply hP, P661.sidesPath_apply hP, h4]
    unfold jumpSize; rw [h2, sub_self, norm_zero]
  obtain ⟨i, rfl⟩ := key
  refine ⟨i, ?_, rfl⟩
  by_contra hi
  rw [size_tick hP, rise_end (not_lt.1 hi)] at h; exact h rfl

/-- The child of a step has nearly the size of the jump. -/
theorem rise_child (hP : 0 < P) {ε : ℝ} (hε : 0 ≤ ε) {i : ℕ} {e} (he : (callerTrace x c)[i]? = some e)
    (hr : ∀ side runs, e.step = .face side runs → |(runs.length : ℝ) - runs.sum| < ε * P) :
    |rise x c P i - (e.child.filling.1 : ℝ) / P| ≤ ε + 2 / P := by
  have h := step_total (sides_step x c he)
  obtain ⟨h1, h2⟩ := child_length (List.mem_of_getElem? he)
  have h3 : rise x c P i = |change e.step| / P := by
    unfold rise sum
    rw [← h, ← abs_of_pos hP, ← abs_div, abs_of_pos hP]
    congr 1; ring
  rw [h3, ← sub_div, abs_div, abs_of_pos hP, div_le_iff₀ hP, add_mul, div_mul_cancel₀ _ hP.ne']
  cases hs : e.step with
  | bridge s j =>
    rw [← h1 s j hs]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    simp only [change, abs_neg]
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ j + 2), add_sub_cancel_left, abs_two]
    have := mul_nonneg hε hP.le
    linarith
  | face s runs =>
    have h4 := abs_lt.1 (hr s runs hs)
    rw [← h2 s runs hs]
    simp only [change]
    have h5 : (0 : ℝ) ≤ runs.sum := Nat.cast_nonneg _
    have h6 := (abs_abs_sub_abs_le ((runs.length : ℝ) - 2) (runs.sum : ℝ))
    rw [abs_of_nonneg h5] at h6
    refine h6.trans (abs_le.2 ⟨?_, ?_⟩) <;> linarith [h4.1, h4.2]

/-! ### Counting -/

theorem count_set {α : Type*} (M : List α) (q : α → Bool) :
    ∃ s : Finset ℕ, s.card = M.countP q ∧ ∀ i ∈ s, ∃ e, M[i]? = some e ∧ q e = true := by
  induction M with
  | nil => exact ⟨∅, rfl, by simp⟩
  | cons a M ih =>
    obtain ⟨s, h1, h2⟩ := ih
    have h3 : ∀ i ∈ s.map ⟨Nat.succ, Nat.succ_injective⟩, ∃ e, (a :: M)[i]? = some e ∧ q e = true := fun i hi => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
      simpa using h2 j hj
    by_cases ha : q a = true
    · refine ⟨insert 0 (s.map ⟨Nat.succ, Nat.succ_injective⟩), ?_, fun i hi => ?_⟩
      · rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, h1, List.countP_cons_of_pos ha]
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · exact ⟨a, rfl, ha⟩
        · exact h3 i hi
    · exact ⟨_, by rw [Finset.card_map, h1, List.countP_cons_of_neg ha], h3⟩

/-- Numbers of children which are at least as large as, and larger than, the child of number i. -/
theorem sorted_count {i : ℕ} {d} (h : (callerChildren x c)[i]? = some d) :
    i + 1 ≤ (callerChildren x c).countP (fun a => decide (d.disk.filling.1 ≤ a.disk.filling.1)) ∧
      (callerChildren x c).countP (fun a => decide (d.disk.filling.1 < a.disk.filling.1)) ≤ i := by
  have hi := (List.getElem?_eq_some_iff.1 h).1
  constructor
  · have h1 : ((callerChildren x c).take (i + 1)).countP (fun a => decide (d.disk.filling.1 ≤ a.disk.filling.1)) = i + 1 := by
      rw [List.countP_eq_length.2, List.length_take, min_eq_left hi]
      intro a ha
      obtain ⟨j, hj⟩ := List.getElem?_of_mem ha
      have hj' := (List.getElem?_eq_some_iff.1 hj).1
      rw [List.length_take] at hj'
      rw [List.getElem?_take_of_lt (by omega)] at hj
      exact decide_eq_true (children_sorted x c (by omega) h hj)
    rw [← h1]
    exact (List.take_sublist _ _).countP_le
  · rw [← List.take_append_drop i (callerChildren x c), List.countP_append]
    have h1 : ((callerChildren x c).drop i).countP (fun a => decide (d.disk.filling.1 < a.disk.filling.1)) = 0 := by
      rw [List.countP_eq_zero]
      intro a ha
      obtain ⟨j, hj⟩ := List.getElem?_of_mem ha
      rw [List.getElem?_drop] at hj
      have := children_sorted x c (Nat.le_add_right i j) hj h
      simpa using this
    rw [h1, add_zero]
    exact List.countP_le_length.trans (List.length_take_le _ _)

/-- Children which count are the disks of steps, or the last survivor. -/
theorem count_split (q : ℕ → Prop) [DecidablePred q] : (callerChildren x c).countP (fun a => decide (q a.disk.filling.1)) =
    (callerTrace x c).countP (fun e => decide (q e.child.filling.1)) +
      (terminalCaller x c).toList.countP (fun a => decide (q a.disk.filling.1)) := by
  rw [P910.children_eq, (List.mergeSort_perm _ _).countP_eq, List.countP_append, List.countP_map]
  congr 1
  refine List.countP_congr fun e _ => ?_
  simp [P910.detached_disk]

end CriticalFK.P1880
