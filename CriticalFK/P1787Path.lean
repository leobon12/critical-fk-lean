import CriticalFK.P1695Spot
import CriticalFK.P1694Route

/-! P1787: the path of a sweep and the side lengths of its caller, for one map; values of limits of paths, from the right. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1787
open S08 I01 P1153 P1159 P1163 P560 P1695 P1694

theorem side_step {b b' : SideLengths} {e : F14.Step} (h : lengthStep b e = some b') :
    ((b'.left : ℤ) = b.left + if (forgetStep e).1 = .left then (forgetStep e).2 else 0) ∧
      ((b'.right : ℤ) = b.right + if (forgetStep e).1 = .right then (forgetStep e).2 else 0) := by
  cases e with
  | bridge s j =>
    simp only [lengthStep] at h
    split_ifs at h with h1
    cases h
    cases s <;> simp [SideLengths.get, SideLengths.set, forgetStep, F14.Step.side, F14.Step.increment] at h1 ⊢ <;> omega
  | face s runs =>
    simp only [lengthStep] at h
    split_ifs at h with h1
    cases h
    cases s <;> simp [SideLengths.get, SideLengths.set, forgetStep, F14.Step.side, F14.Step.increment] at h1 ⊢ <;> omega

/-- The moves between two steps give the change of the sides. -/
theorem word_sides {k : ℕ} (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1)) (l L : ℕ) (hL : l + L ≤ (callerTrace x d).length) :
    ∀ n ≤ L, (((((((callerTrace x d).drop l).take L).map fun e => forgetStep e.step).take n).map
        fun z => if z.1 = .left then z.2 else 0).sum = ((P661.callerSides x d (l + n)).left : ℤ) - (P661.callerSides x d l).left) ∧
      (((((((callerTrace x d).drop l).take L).map fun e => forgetStep e.step).take n).map
        fun z => if z.1 = .right then z.2 else 0).sum = ((P661.callerSides x d (l + n)).right : ℤ) - (P661.callerSides x d l).right) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 : (callerTrace x d)[l + n]? = some (callerTrace x d)[l + n] := List.getElem?_eq_getElem (by omega)
    obtain ⟨h4, h5⟩ := side_step (sides_step x d h3)
    have h6 : (((callerTrace x d).drop l).take L).map (fun e => forgetStep e.step) = _ := rfl
    have h7 : ((((callerTrace x d).drop l).take L).map fun e => forgetStep e.step)[n]? = some (forgetStep (callerTrace x d)[l + n].step) := by
      rw [List.getElem?_map, List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop, h3]; rfl
    rw [List.take_add_one, h7]
    simp only [List.map_append, List.sum_append, h1, h2, Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show l + (n + 1) = l + n + 1 by omega, h4, h5]
    constructor <;> ring

/-- **The path of the word of a window.** -/
theorem word_path {k : ℕ} (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1)) {l L : ℕ} (hL : l + L ≤ (callerTrace x d).length)
    {P : ℝ} (hP : 1 < P) (r : ℝ≥0) :
    stepWordPath P (((callerTrace x d).drop l).take L |>.map fun e => forgetStep e.step) r =
      vec P (P661.callerSides x d (l + min ⌊r / P163.clockMesh P⌋₊ L)) - vec P (P661.callerSides x d l) := by
  have h : 0 < Real.toNNReal (1 / F05.peelingTime P) := P163.clockMesh_pos hP
  set w := (((callerTrace x d).drop l).take L).map fun e => forgetStep e.step with hw
  have hlen : w.length ≤ L := by rw [hw, List.length_map, List.length_take]; exact min_le_left _ _
  have h1 : stepWordPath P w r = WithLp.toLp 2 ![
      ((((w.take ⌊r / P163.clockMesh P⌋₊).map (fun z => if z.1 = .left then z.2 else 0)).sum : ℤ) : ℝ) / P,
      ((((w.take ⌊r / P163.clockMesh P⌋₊).map (fun z => if z.1 = .right then z.2 else 0)).sum : ℤ) : ℝ) / P] := by
    unfold stepWordPath GMCTilings.stepPath
    rw [dite_eq_left h]
    rfl
  have h2 : w.take ⌊r / P163.clockMesh P⌋₊ = w.take (min ⌊r / P163.clockMesh P⌋₊ L) := by
    rcases le_total ⌊r / P163.clockMesh P⌋₊ L with h3 | h3
    · rw [min_eq_left h3]
    · rw [min_eq_right h3, List.take_of_length_le hlen, List.take_of_length_le (hlen.trans h3)]
  obtain ⟨h3, h4⟩ := word_sides x d l L hL _ (min_le_right ⌊r / P163.clockMesh P⌋₊ L)
  rw [h1, h2, h3, h4]
  ext i
  fin_cases i
  · simp [vec, sub_div]
  · simp [vec, sub_div]

/-- A limit of paths, read from the right. -/
theorem right_value {W : ℕ → S12.SidePath} {w : S12.SidePath} (hW : Tendsto W atTop (𝓝 w)) {B : Set ℝ≥0} (hB : B.Countable) {u u' : ℝ≥0}
    (hu : u < u') {Y : ℝ≥0 → E2} {y : E2} (hY : Tendsto Y (𝓝[>] u) (𝓝 y))
    (h : ∀ r, u < r → r < u' → r ∉ B → Tendsto (fun j => W j r) atTop (𝓝 (Y r))) : w u = y := by
  have hB' := (hB.union (P1311.jumps_countable w)).image ((↑) : ℝ≥0 → ℝ)
  have hR := hB'.dense_compl ℝ
  have hf : ∃ᶠ r in 𝓝[>] u, (w r, Y r) ∈ diagonal E2 := by
    refine frequently_iff.2 fun {U} hU => ?_
    obtain ⟨q, hq, hU⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hU
    obtain ⟨r, h1, h2⟩ := hR.exists_between (NNReal.coe_lt_coe.2 (lt_min hq hu))
    have h3 : (0 : ℝ) ≤ r := u.2.trans h2.1.le
    lift r to ℝ≥0 using h3
    have h4 : r ∉ B ∪ {r | ¬ ContinuousAt (fun r => w r) r} := fun h => h1 ⟨r, h, rfl⟩
    rw [mem_union, not_or] at h4
    have h5 : u < r := NNReal.coe_lt_coe.1 h2.1
    have h6 : r < min q u' := NNReal.coe_lt_coe.1 h2.2
    exact ⟨r, hU ⟨h5, h6.trans_le (min_le_left _ _)⟩,
      tendsto_nhds_unique ((eval_at (not_not.1 h4.2)).tendsto.comp hW) (h r h5 (h6.trans_le (min_le_right _ _)) h4.1)⟩
  exact isClosed_diagonal.mem_of_frequently_of_tendsto hf (((w.cadlag.isRightContinuous u : Tendsto _ _ _)).prodMk_nhds hY)

theorem right_shift (X : S12.SidePath) (σ u : ℝ≥0) : Tendsto (fun r => X (σ + r)) (𝓝[>] u) (𝓝 (X (σ + u))) := by
  refine Tendsto.comp (X.cadlag.isRightContinuous (σ + u)) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · exact ((continuous_const.add continuous_id).tendsto u).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr using add_lt_add_right hr σ

/-- Steps and times. -/
theorem shift_lim {P : ℕ → ℝ} (hP : ∀ j, 1 < P j) (hT : Tendsto (fun j => F05.peelingTime (P j)) atTop atTop) {l : ℕ → ℕ} {σ : ℝ≥0}
    (hl : Tendsto (fun j => (l j : ℝ) / F05.peelingTime (P j)) atTop (𝓝 σ)) (u : ℝ≥0) :
    Tendsto (fun j => ((l j + ⌊u / P163.clockMesh (P j)⌋₊ : ℕ) : ℝ) / F05.peelingTime (P j)) atTop (𝓝 (σ + u : ℝ≥0)) := by
  have h1 := (tendsto_nat_floor_mul_div_atTop u.2).comp hT
  rw [NNReal.coe_add]
  refine (hl.add h1).congr fun j => ?_
  have hP := P163.clock_pos (hP j)
  have hm : (P163.clockMesh (P j) : ℝ) = 1 / F05.peelingTime (P j) := Real.coe_toNNReal _ (by positivity)
  have h2 : ⌊u / P163.clockMesh (P j)⌋₊ = ⌊(u : ℝ) * F05.peelingTime (P j)⌋₊ := by
    have h3 : ((u / P163.clockMesh (P j) : ℝ≥0) : ℝ) = (u : ℝ) * F05.peelingTime (P j) := by rw [NNReal.coe_div, hm, div_div_eq_mul_div, div_one]
    rw [← h3]
    refine (Nat.floor_eq_iff (zero_le (a := u / P163.clockMesh (P j)))).2 ⟨?_, ?_⟩
    · exact NNReal.coe_le_coe.1 (by rw [NNReal.coe_natCast, h3]; exact Nat.floor_le (by positivity))
    · exact NNReal.coe_lt_coe.1 (by push_cast; rw [← NNReal.coe_div, h3]; exact Nat.lt_floor_add_one _)
  rw [h2, Nat.cast_add, add_div]; rfl

theorem steps_lt {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) {f h : ℕ → ℕ} {s t : ℝ} (hf : Tendsto (fun j => (f j : ℝ) / T j) atTop (𝓝 s))
    (hh : Tendsto (fun j => (h j : ℝ) / T j) atTop (𝓝 t)) (hst : s < t) : ∀ᶠ j in atTop, f j < h j := by
  filter_upwards [hf.eventually_lt hh hst, hT.eventually_gt_atTop 0] with j h1 h2
  exact_mod_cast (div_lt_div_iff_of_pos_right h2).1 h1

theorem steps_le {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) {f h : ℕ → ℕ} {s t : ℝ≥0} (hf : Tendsto (fun j => (f j : ℝ) / T j) atTop (𝓝 (s : ℝ)))
    (hh : Tendsto (fun j => (h j : ℝ) / T j) atTop (𝓝 (t : ℝ))) (h1 : ∃ᶠ j in atTop, f j ≤ h j) : s ≤ t := by
  by_contra h2
  obtain ⟨j, h3, h4⟩ := (h1.and_eventually (steps_lt hT hh hf (NNReal.coe_lt_coe.2 (not_le.1 h2)))).exists
  omega

end CriticalFK.P1787
#print axioms CriticalFK.P1787.word_path
#print axioms CriticalFK.P1787.right_value
