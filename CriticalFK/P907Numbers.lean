import CriticalFK.P658Contracts
import CriticalFK.P953Root
import CriticalFK.P954Gap3
import CriticalFK.P483Split

/-! P907: the root numbers of the finite and of the limit fan are the SAME sequence `v` (`v 0` the source, `v (j+1)` the target `j`).
Then the first eligible slot, the split and the places of all entries converge. Deterministic. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P907
open S48 P658 P798

/-- The numbers of the finite root, from the row of the limit fan. -/
def nums (v : ℕ → ℝ) : Numbers := (v 0, fun j => v (j + 1))
def row (z : Numbers) : ℕ → ℝ := fun j => Nat.casesOn j z.1 z.2

theorem row_nums (v : ℕ → ℝ) : row (nums v) = v := by funext j; cases j <;> rfl
theorem nums_row (z : Numbers) : nums (row z) = z := rfl
theorem nums_measurable : Measurable nums := (measurable_pi_apply 0).prodMk (Measurable.of_eval fun j => measurable_pi_apply _)
theorem row_measurable : Measurable row := by
  refine Measurable.of_eval fun j => ?_
  cases j with
  | zero => exact measurable_fst
  | succ j => exact (measurable_pi_apply j).comp measurable_snd

theorem slot_eq {k : ℕ} {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (hk : 0 < k) : slot k r = ⌊r * k⌋₊ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine Nat.mod_eq_of_lt ((Nat.floor_lt (by positivity)).2 ?_)
  nlinarith

theorem slot_tendsto {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    Tendsto (fun n => (slot (k n) r : ℝ) / k n) atTop (𝓝 r) := by
  have hkR : Tendsto (fun n => (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have h2 : Tendsto (fun n => r - 1 / (k n : ℝ)) atTop (𝓝 r) := by
    simpa using tendsto_const_nhds.sub (hkR.const_div_atTop 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 tendsto_const_nhds ?_ ?_
  · filter_upwards [hk.eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < k n := by exact_mod_cast hn
    rw [slot_eq h0 h1 hn, le_div_iff₀ hn', sub_mul, one_div, inv_mul_cancel₀ hn'.ne']
    linarith [Nat.lt_floor_add_one (r * (k n : ℝ))]
  · filter_upwards [hk.eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < k n := by exact_mod_cast hn
    rw [slot_eq h0 h1 hn, div_le_iff₀ hn']
    exact Nat.floor_le (by positivity)

section window
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}
variable {k : ℕ → ℕ} {w : ℕ → Window}

theorem window_tendsto (h : Approaches Φ k w) :
    Tendsto (fun n => (((w n).getD (0, k n)).1 : ℝ) / k n) atTop (𝓝 (startRim Φ.start).lo) ∧
    Tendsto (fun n => (((w n).getD (0, k n)).2 : ℝ) / k n) atTop (𝓝 (startRim Φ.start).hi) := by
  have hz : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  constructor
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hz)
    refine .of_forall fun n => ?_
    have hf := h.2 n
    rw [Real.dist_eq]
    cases hw : w n with
    | none =>
      rw [hw] at hf
      have hf : Φ.start = none := hf
      simp only [Option.getD_none, hf, startRim, Rim.whole, Nat.cast_zero, zero_div, sub_zero, abs_zero]
      positivity
    | some p =>
      rw [hw] at hf
      obtain ⟨-, -, q, h1, h2, -⟩ := hf
      simp only [Option.getD_some, h1, startRim]
      exact h2.le
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hz)
    filter_upwards [h.1.eventually_gt_atTop 0] with n hn
    have hn' : (k n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hf := h.2 n
    rw [Real.dist_eq]
    cases hw : w n with
    | none =>
      rw [hw] at hf
      have hf : Φ.start = none := hf
      simp only [Option.getD_none, hf, startRim, Rim.whole, div_self hn', sub_self, abs_zero]
      positivity
    | some p =>
      rw [hw] at hf
      obtain ⟨-, -, q, h1, -, h2⟩ := hf
      simp only [Option.getD_some, h1, startRim]
      exact h2.le

/-- Large windows are valid. -/
theorem window_valid (h : Approaches Φ k w) (hS : ∀ q, Φ.start = some q → 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 1) :
    ∀ᶠ n in atTop, 2 ≤ k n ∧ P657.ValidWindow (k n) (w n) := by
  have hhi : 0 < (startRim Φ.start).hi := by
    cases hs : Φ.start with
    | none => exact one_pos
    | some q => exact (hS q hs).1.trans_lt (hS q hs).2.1
  have hkR : Tendsto (fun n => (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.1
  have h3 := (window_tendsto h).2.eventually (lt_mem_nhds (half_lt_self hhi))
  filter_upwards [h.1.eventually_ge_atTop 2, h3, (hkR.const_mul_atTop (half_pos hhi)).eventually_ge_atTop 2] with n h1 h2 h4
  refine ⟨h1, fun p hp => ?_⟩
  have hf := h.2 n
  rw [hp] at hf h2
  have hk0 : (0 : ℝ) < k n := by exact_mod_cast (by omega : 0 < k n)
  simp only [Option.getD_some, lt_div_iff₀ hk0] at h2
  refine ⟨hf.1, hf.2.1, ?_⟩
  exact_mod_cast (h4.trans h2.le)

/-- Rows for which everything converges. -/
structure GoodRow (Φ : FanSpace T Z) (v : ℕ → ℝ) : Prop where
  unit : ∀ j, 0 < v j ∧ v j < 1
  ends : ∀ j, v (j + 1) ≠ (startRim Φ.start).lo ∧ v (j + 1) ≠ (startRim Φ.start).hi
  wrap : ∀ j, v (j + 1) + v 0 ≠ 1
  first : ∃ u, (startRim Φ.start).First (fun j => v (j + 1)) u

theorem eligible_iff (h : Approaches Φ k w) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (hl : r ≠ (startRim Φ.start).lo) (hr : r ≠ (startRim Φ.start).hi) :
    ∀ᶠ n in atTop, (Eligible (k n) (w n) (slot (k n) r) ↔ r ∈ Ioo (startRim Φ.start).lo (startRim Φ.start).hi) := by
  have hs := slot_tendsto h.1 h0 h1
  obtain ⟨hlo, hhi⟩ := window_tendsto h
  have ha : ∀ᶠ n in atTop, (((w n).getD (0, k n)).1 ≤ slot (k n) r ↔ (startRim Φ.start).lo < r) := by
    rcases lt_or_gt_of_ne hl with hc | hc
    · filter_upwards [hs.eventually_lt hlo hc, h.1.eventually_gt_atTop 0] with n g1 g2
      have g2' : (0 : ℝ) < k n := by exact_mod_cast g2
      rw [div_lt_div_iff_of_pos_right g2'] at g1
      have g1' : slot (k n) r < ((w n).getD (0, k n)).1 := by exact_mod_cast g1
      exact iff_of_false (not_le.2 g1') (not_lt.2 hc.le)
    · filter_upwards [hlo.eventually_lt hs hc, h.1.eventually_gt_atTop 0] with n g1 g2
      have g2' : (0 : ℝ) < k n := by exact_mod_cast g2
      rw [div_lt_div_iff_of_pos_right g2'] at g1
      have g1' : ((w n).getD (0, k n)).1 < slot (k n) r := by exact_mod_cast g1
      exact iff_of_true g1'.le hc
  have hb : ∀ᶠ n in atTop, (slot (k n) r < ((w n).getD (0, k n)).2 ↔ r < (startRim Φ.start).hi) := by
    rcases lt_or_gt_of_ne hr with hc | hc
    · filter_upwards [hs.eventually_lt hhi hc, h.1.eventually_gt_atTop 0] with n g1 g2
      have g2' : (0 : ℝ) < k n := by exact_mod_cast g2
      rw [div_lt_div_iff_of_pos_right g2'] at g1
      exact iff_of_true (by exact_mod_cast g1) hc
    · filter_upwards [hhi.eventually_lt hs hc, h.1.eventually_gt_atTop 0] with n g1 g2
      have g2' : (0 : ℝ) < k n := by exact_mod_cast g2
      rw [div_lt_div_iff_of_pos_right g2'] at g1
      have g1' : ((w n).getD (0, k n)).2 < slot (k n) r := by exact_mod_cast g1
      exact iff_of_false (not_lt.2 g1'.le) (not_lt.2 hc.le)
  filter_upwards [ha, hb, hs.eventually (lt_mem_nhds h0)] with n g1 g2 g3
  have hp : 0 < slot (k n) r := by
    rcases Nat.eq_zero_or_pos (slot (k n) r) with e | e
    · rw [e] at g3; simp at g3
    · exact e
  exact ⟨fun ⟨_, c, d⟩ => ⟨g1.1 c, g2.1 d⟩, fun ⟨c, d⟩ => ⟨hp, g1.2 c, g2.2 d⟩⟩

theorem first_slot (h : Approaches Φ k w) {v : ℕ → ℝ} (hv : GoodRow Φ v) {u : ℝ} (hu : (startRim Φ.start).First (fun j => v (j + 1)) u) :
    ∀ᶠ n in atTop, firstSlot (k n) (w n) (nums v) = slot (k n) u := by
  obtain ⟨j, hj, hm, hlt⟩ := hu
  have key : ∀ i, ∀ᶠ n in atTop, (Eligible (k n) (w n) (slot (k n) (v (i + 1))) ↔ v (i + 1) ∈ Ioo (startRim Φ.start).lo (startRim Φ.start).hi) :=
    fun i => eligible_iff h (hv.unit _).1 (hv.unit _).2 (hv.ends i).1 (hv.ends i).2
  filter_upwards [(eventually_all_finite (Set.finite_Iic j)).2 fun i _ => key i] with n hn
  have h1 : Eligible (k n) (w n) (slot (k n) ((nums v).2 j)) := (hn j (mem_Iic.2 le_rfl)).2 (by rw [show v (j + 1) = u from hj]; exact hm)
  have hex : ∃ i, Eligible (k n) (w n) (slot (k n) ((nums v).2 i)) := ⟨j, h1⟩
  have hf : Nat.find hex = j := (Nat.find_eq_iff hex).2 ⟨h1, fun i hi hc => hlt i hi ((hn i (mem_Iic.2 hi.le)).1 hc)⟩
  rw [firstSlot, dite_eq_left hex, hf]
  exact congrArg (slot (k n)) hj

/-- The splits converge to (target, 1 - target). -/
theorem split_tendsto (h : Approaches Φ k w) {v : ℕ → ℝ} (hv : GoodRow Φ v) {u : ℝ} (hu : (startRim Φ.start).First (fun j => v (j + 1)) u) :
    Tendsto (fun n => ((numberSplit (k n) (w n) (nums v)).left : ℝ) / k n) atTop (𝓝 u) ∧
    Tendsto (fun n => ((numberSplit (k n) (w n) (nums v)).right : ℝ) / k n) atTop (𝓝 (1 - u)) := by
  obtain ⟨j, hj, -⟩ := id hu
  have h0 : 0 < u := hj ▸ (hv.unit (j + 1)).1
  have h1 : u < 1 := hj ▸ (hv.unit (j + 1)).2
  have hs := slot_tendsto h.1 h0 h1
  have hkR : Tendsto (fun n => (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.1
  have hi : Tendsto (fun n => 1 / (k n : ℝ)) atTop (𝓝 0) := hkR.const_div_atTop 1
  have hpos : ∀ᶠ n in atTop, 0 < slot (k n) u ∧ slot (k n) u < k n := by
    filter_upwards [hs.eventually (lt_mem_nhds h0), h.1.eventually_gt_atTop 0] with n g1 g2
    refine ⟨?_, Nat.mod_lt _ g2⟩
    rcases Nat.eq_zero_or_pos (slot (k n) u) with e | e
    · rw [e] at g1; simp at g1
    · exact e
  constructor
  · refine Tendsto.congr' ?_ (by simpa using hs.sub hi)
    filter_upwards [first_slot h hv hu, hpos] with n g1 g2
    simp only [numberSplit, relativeSplit, g1]
    rw [Nat.cast_sub g2.1, sub_div, Nat.cast_one, one_div]
  · refine Tendsto.congr' ?_ (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hs |>.sub hi)
    filter_upwards [first_slot h hv hu, hpos] with n g1 g2
    have hk0 : (k n : ℝ) ≠ 0 := by exact_mod_cast (by omega : k n ≠ 0)
    simp only [numberSplit, relativeSplit, g1]
    rw [show k n - 1 - slot (k n) u = k n - (1 + slot (k n) u) by omega, Nat.cast_sub (by omega)]
    push_cast
    field_simp
    ring

/-- The place of an entry, counted from the root of the disk. -/
theorem place_tendsto (h : Tendsto k atTop atTop) {p s : ℝ} (hp : 0 < p ∧ p < 1) (hs : 0 < s ∧ s < 1) (hne : p + s ≠ 1) :
    Tendsto (fun n => (((slot (k n) p + slot (k n) s) % k n : ℕ) : ℝ) / k n) atTop (𝓝 (Int.fract (p + s))) := by
  have h1 := (slot_tendsto h hp.1 hp.2).add (slot_tendsto h hs.1 hs.2)
  rcases lt_or_gt_of_ne hne with hc | hc
  · rw [Int.fract_eq_self.2 ⟨by linarith, hc⟩]
    refine h1.congr' ?_
    filter_upwards [h1.eventually (gt_mem_nhds hc), h.eventually_gt_atTop 0] with n g1 g2
    have g2' : (0 : ℝ) < k n := by exact_mod_cast g2
    rw [← add_div, div_lt_one g2'] at g1
    rw [Nat.mod_eq_of_lt (by exact_mod_cast g1), Nat.cast_add, add_div]
  · have e : Int.fract (p + s) = p + s - 1 := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, 1, by push_cast; ring⟩
    rw [e]
    refine (h1.sub_const 1).congr' ?_
    filter_upwards [h1.eventually (lt_mem_nhds hc), h.eventually_gt_atTop 0] with n g1 g2
    have g2' : (0 : ℝ) < k n := by exact_mod_cast g2
    rw [← add_div, one_lt_div g2'] at g1
    have g3 : k n < slot (k n) p + slot (k n) s := by exact_mod_cast g1
    have g4 : slot (k n) p < k n := Nat.mod_lt _ g2
    have g5 : slot (k n) s < k n := Nat.mod_lt _ g2
    rw [Nat.mod_eq_sub_mod g3.le, Nat.mod_eq_of_lt (by omega), Nat.cast_sub g3.le, Nat.cast_add]
    field_simp

end window
end CriticalFK.P907
#print axioms CriticalFK.P907.split_tendsto
#print axioms CriticalFK.P907.place_tendsto
#print axioms CriticalFK.P907.window_valid
