import CriticalFK.P163FinitePath

/-! Positivity of every discrete prefix is exactly admissibility of the
target-retaining length updates; no balanced-component rule is used. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08 F14

lemma moveStep_increment (a : RawMove) : (moveStep a).increment = a.2 := by
  unfold moveStep
  split_ifs with h
  · simp only [Step.increment]
    omega
  · simp only [Step.increment, List.length_replicate]
    omega

lemma moveStep_side (a : RawMove) : (moveStep a).side = a.1 := by
  unfold moveStep
  split_ifs <;> rfl

lemma lengthStep_move (b : SideLengths) (a : RawMove) :
    lengthStep b (moveStep a) =
      if 0 ≤ (b.get a.1 : ℤ) + a.2 then
        some (b.set a.1 ((b.get a.1 : ℤ) + a.2).toNat) else none := by
  by_cases h : a.2 ≤ -2
  · rw [moveStep, ite_eq_left h]
    simp only [lengthStep]
    split_ifs <;> first | rfl | (congr 2; omega) | omega
  · rw [moveStep, ite_eq_right h]
    simp only [lengthStep, List.length_replicate]
    split_ifs <;> first | rfl | (congr 2; omega) | omega

def lengthPair (b : SideLengths) : ℝ × ℝ := (b.left, b.right)

lemma lengthStep_move_eval {b c : SideLengths} {a : RawMove}
    (hc : lengthStep b (moveStep a) = some c) :
    lengthPair c = lengthPair b + rawVector a := by
  rw [lengthStep_move] at hc
  split_ifs at hc with h
  obtain rfl := Option.some.inj hc
  rcases a with ⟨s, d⟩
  have hcast : (((b.get s : ℤ) + d).toNat : ℝ) = (b.get s : ℝ) + d := by
    exact_mod_cast Int.toNat_of_nonneg h
  cases s <;> simpa [lengthPair, SideLengths.set, SideLengths.get, rawVector] using hcast

lemma lengthStep_move_exists (b : SideLengths) (a : RawMove)
    (h : 0 ≤ (lengthPair b + rawVector a).1 ∧ 0 ≤ (lengthPair b + rawVector a).2) :
    ∃ c, lengthStep b (moveStep a) = some c := by
  have hn : 0 ≤ (b.get a.1 : ℤ) + a.2 := by
    rcases a with ⟨s, d⟩
    cases s
    · have hp : 0 ≤ (b.left : ℝ) + d := by simpa [lengthPair, rawVector] using h.1
      exact_mod_cast hp
    · have hp : 0 ≤ (b.right : ℝ) + d := by simpa [lengthPair, rawVector] using h.2
      exact_mod_cast hp
  exact ⟨_, by rw [lengthStep_move, ite_eq_left hn]⟩

lemma runLengths_append (b : SideLengths) (u v : List Step) :
    runLengths b (u ++ v) = (runLengths b u).bind (fun c => runLengths c v) := by
  induction u generalizing b with
  | nil => rfl
  | cons a u ih =>
    simp only [List.cons_append, runLengths, ih, Option.bind_assoc]

lemma wordEndpoint_succ {n : ℕ} (b : SideLengths) (w : Fin (n + 1) → RawMove) :
    wordEndpoint b w = (wordEndpoint b (fun i : Fin n => w i.castSucc)).bind
      (fun c => lengthStep c (moveStep (w (Fin.last n)))) := by
  rw [wordEndpoint, List.ofFn_succ_last, List.map_append, runLengths_append]
  simp [wordEndpoint, runLengths]

lemma wordVector_succ_last {n : ℕ} (w : Fin (n + 1) → RawMove) :
    wordVector w (n + 1) = wordVector (fun i : Fin n => w i.castSucc) n +
      rawVector (w (Fin.last n)) := by
  simp only [wordVector, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last,
    Nat.lt_succ_self, ↓reduceIte]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp [i.isLt, i.isLt.trans (Nat.lt_succ_self n)]

lemma wordEndpoint_eval {n : ℕ} (b : SideLengths) (w : Fin n → RawMove)
    {c : SideLengths} (hc : wordEndpoint b w = some c) :
    lengthPair c = lengthPair b + wordVector w n := by
  induction n generalizing c with
  | zero =>
    obtain rfl : b = c := Option.some.inj hc
    simp [wordVector]
  | succ n ih =>
    rw [wordEndpoint_succ, Option.bind_eq_some_iff] at hc
    obtain ⟨d, hd, hc⟩ := hc
    rw [lengthStep_move_eval hc, ih _ hd, wordVector_succ_last, add_assoc]

lemma wordVector_castSucc {n : ℕ} (w : Fin (n + 1) → RawMove) {j : ℕ} (hj : j ≤ n) :
    wordVector w j = wordVector (fun i : Fin n => w i.castSucc) j := by
  simp only [wordVector, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last,
    not_lt.mpr hj, ↓reduceIte, add_zero]

lemma wordEndpoint_exists {n : ℕ} (b : SideLengths) (w : Fin n → RawMove)
    (hp : ∀ j ≤ n, 0 ≤ (lengthPair b + wordVector w j).1 ∧
      0 ≤ (lengthPair b + wordVector w j).2) :
    ∃ c, wordEndpoint b w = some c := by
  induction n with
  | zero => exact ⟨b, rfl⟩
  | succ n ih =>
    obtain ⟨d, hd⟩ := ih (fun i => w i.castSucc) (by
      intro j hj
      simpa only [wordVector_castSucc w hj] using hp j (hj.trans (Nat.le_succ n)))
    have he := wordEndpoint_eval b (fun i => w i.castSucc) hd
    obtain ⟨c, hc⟩ := lengthStep_move_exists d (w (Fin.last n)) (by
      rw [he, add_assoc, ← wordVector_succ_last]
      exact hp (n + 1) le_rfl)
    exact ⟨c, by rw [wordEndpoint_succ, hd]; exact hc⟩

#print axioms wordEndpoint_exists
end CriticalFK.P163
