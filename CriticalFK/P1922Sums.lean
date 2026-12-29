import CriticalFK.H22Defs
import CriticalFK.P529
import CriticalFK.P161Lists
import CriticalFK.P420Pushforward

/-! P1922: sums of the nuisance weights. Lists of decorations of a word, runs with given number and sum (also with the
size-biased first run), free terminal disks, and the product over all items. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1922
open I01 P161 P1751

/-- Lists with independent letters along a word. -/
theorem word_sum {A B : Type*} (g : A → B → ℝ≥0∞) (w : List A) :
    (∑' l : List B, if l.length = w.length then ((w.zip l).map fun q => g q.1 q.2).prod else 0) =
      (w.map fun a => ∑' d, g a d).prod := by
  induction w with
  | nil =>
    rw [tsum_eq_single []]
    · simp
    · intro l hl; rw [ite_eq_right]; simpa using hl
  | cons a w ih =>
    rw [tsum_list_cons _ (by simp)]
    simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, List.map_cons, List.prod_cons]
    rw [← ih, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun d => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun l => by split_ifs <;> simp

/-- Runs with weight (first run + 1). -/
theorem head_count (k s : ℕ) :
    lenSum (k + 1) (fun r => if r.sum = s then (r.headD 0 : ℝ≥0∞) + 1 else 0) = (Nat.multichoose (k + 2) s : ℝ≥0∞) := by
  have hN : ∀ s, lenSum (k + 1) (fun r => if r.sum = s then (1 : ℝ≥0∞) else 0) = (Nat.multichoose (k + 1) s : ℝ≥0∞) :=
    fun s => lenSum_count (k + 1) s
  induction s with
  | zero =>
    have h := hN 0
    rw [Nat.multichoose_zero_right] at h ⊢
    rw [← h]
    refine lenSum_congr fun r _ => ?_
    split_ifs with h0
    · have : r.headD 0 = 0 := by
        cases r with
        | nil => rfl
        | cons a r => simp only [List.sum_cons] at h0; simp only [List.headD_cons]; omega
      rw [this]; simp
    · rfl
  | succ s ih =>
    have h1 : lenSum (k + 1) (fun r => if r.sum = s + 1 then (r.headD 0 : ℝ≥0∞) + 1 else 0) =
        lenSum k (fun r => if r.sum = s + 1 then 1 else 0) +
          ∑' a : ℕ, lenSum k (fun r => if a + r.sum = s then (a : ℝ≥0∞) + 1 + 1 else 0) := by
      rw [lenSum_succ, tsum_eq_zero_add' ENNReal.summable]
      congr 1
      · exact lenSum_congr fun r _ => by simp
      · refine tsum_congr fun a => lenSum_congr fun r _ => ?_
        simp only [List.sum_cons, List.headD_cons, Nat.cast_add, Nat.cast_one]
        exact if_congr (by omega) rfl rfl
    have h2 : (∑' a : ℕ, lenSum k (fun r => if a + r.sum = s then (a : ℝ≥0∞) + 1 + 1 else 0)) =
        lenSum (k + 1) (fun r => if r.sum = s then (r.headD 0 : ℝ≥0∞) + 1 else 0) +
          lenSum (k + 1) (fun r => if r.sum = s then 1 else 0) := by
      rw [lenSum_succ, lenSum_succ, ← ENNReal.tsum_add]
      refine tsum_congr fun a => ?_
      unfold lenSum
      rw [← ENNReal.tsum_add]
      exact tsum_congr fun r => by
        by_cases h1 : r.length = k <;> by_cases h2 : a + r.sum = s <;> simp [h1, h2]
    rw [h1, h2, ih, hN, show lenSum k (fun r => if r.sum = s + 1 then (1 : ℝ≥0∞) else 0) = _ from lenSum_count k (s + 1),
      Nat.multichoose_succ_succ (k + 1) s, Nat.multichoose_succ_succ k s]
    push_cast; ring

/-- The law of the runs with given number and sum. -/
theorem runs_sum (head : Prop) (l₀ : List ℕ) : ∑' l, runsLaw head l₀.length l₀.sum l = 1 := by
  have key : ∀ (n s : ℕ) (H : List ℕ → ℝ≥0∞) (N : ℕ), N ≠ 0 → lenSum n (fun r => if r.sum = s then H r else 0) = N →
      (∑' l : List ℕ, if l.length = n ∧ l.sum = s then H l * (N : ℝ≥0∞)⁻¹ else 0) = 1 := by
    intro n s H N hN h
    have e : ∀ l : List ℕ, (if l.length = n ∧ l.sum = s then H l * (N : ℝ≥0∞)⁻¹ else 0) =
        (if l.length = n then (if l.sum = s then H l else 0) else 0) * (N : ℝ≥0∞)⁻¹ := fun l => by
      by_cases h1 : l.length = n <;> by_cases h2 : l.sum = s <;> simp [h1, h2]
    rw [tsum_congr e, ENNReal.tsum_mul_right]
    change lenSum n _ * _ = 1
    rw [h]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast hN) (ENNReal.natCast_ne_top N)
  unfold runsLaw
  by_cases hh : head
  · simp only [ite_eq_left hh]
    refine key _ _ _ _ (Nat.choose_pos (by omega)).ne' ?_
    cases l₀ with
    | nil => rw [List.length_nil, lenSum_zero]; simp
    | cons a r =>
      rw [List.length_cons, head_count, Nat.multichoose_eq]
      congr 2; omega
  · simp only [ite_eq_right hh]
    cases l₀ with
    | nil =>
      refine key _ _ _ _ (by simp) ?_
      rw [List.length_nil, lenSum_zero]; simp
    | cons a r =>
      refine key _ _ _ _ (Nat.choose_pos (by simp only [List.length_cons]; omega)).ne' ?_
      rw [List.length_cons, ← Nat.multichoose_eq]
      exact lenSum_count _ _

/-- A retained or absent item. -/
theorem point_sum {A : Type*} (a : A) : (∑' x : A, if x = a then (1 : ℝ≥0∞) else 0) = 1 := by
  rw [tsum_eq_single a fun x hx => ite_eq_right hx, ite_eq_left rfl]

/-- A free terminal disk of a given perimeter. -/
theorem disk_sum (p : ℕ) :
    (∑' o : Option S08.Filling, (o.map fun D => S13.terminalAtomMass (some p) D).getD 0) = 1 := by
  rw [← P529.terminal_mass_sum p]
  have hs : Function.support (fun o : Option S08.Filling => (o.map fun D => S13.terminalAtomMass (some p) D).getD 0) ⊆
      range (some : S08.Filling → Option S08.Filling) := by
    rintro (_ | D) h
    · simp at h
    · exact ⟨D, rfl⟩
  rw [← (Option.some_injective S08.Filling).tsum_eq hs]
  rfl

/-- The product over all items of the three kinds. -/
theorem items_sum {I J K A B C : Type*} [Fintype I] [Fintype J] [Fintype K]
    (a : I → A → ℝ≥0∞) (b : J → B → ℝ≥0∞) (t : K → C → ℝ≥0∞) :
    (∑' n : (I → A) × (J → B) × (K → C), (∏ i, a i (n.1 i)) * (∏ j, b j (n.2.1 j)) * ∏ k, t k (n.2.2 k)) =
      (∏ i, ∑' x, a i x) * (∏ j, ∑' x, b j x) * ∏ k, ∑' x, t k x := by
  rw [ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_prod', mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, P420.tsum_pi_prod]

end CriticalFK.P1922
