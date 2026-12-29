import CriticalFK.P2124Words
import CriticalFK.P2124Shape

/-! P2124: the numbers of a cut in terms of the heights of the word of moves. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2124
open I01 S08 P1230

theorem get_set (b : SideLengths) (s t : F14.Side) (n : ℕ) : (b.set s n).get t = if s = t then n else b.get t := by
  cases s <;> cases t <;> simp [SideLengths.set, SideLengths.get]

theorem step_get {b c : SideLengths} {a : F14.Step} (h : lengthStep b a = some c) (s : F14.Side) :
    (c.get s : ℤ) = b.get s + if a.side = s then a.increment else 0 := by
  cases a with
  | bridge t j =>
    simp only [lengthStep] at h
    split_ifs at h with h1
    cases h
    rw [get_set]
    simp only [F14.Step.side, F14.Step.increment]
    by_cases h2 : t = s
    · subst h2; simp only [ite_true]; omega
    · simp [h2]
  | face t r =>
    simp only [lengthStep] at h
    split_ifs at h with h1
    cases h
    rw [get_set]
    simp only [F14.Step.side, F14.Step.increment]
    by_cases h2 : t = s
    · subst h2; simp only [ite_true]; omega
    · simp [h2]

theorem run_get : ∀ (w : List F14.Step) (b : SideLengths) (n : ℕ) {c}, runLengths b (w.take n) = some c → ∀ s,
    (c.get s : ℤ) = b.get s + val (w.map forgetStep) n s
  | w, b, 0, c, h, s => by
    simp only [List.take_zero, runLengths, Option.some.injEq] at h
    subst h; simp [val]
  | [], b, n + 1, c, h, s => by
    simp only [List.take_nil, runLengths, Option.some.injEq] at h
    subst h; simp [val]
  | a :: w, b, n + 1, c, h, s => by
    simp only [List.take_succ_cons, runLengths] at h
    obtain ⟨d, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    rw [run_get w d n h2 s, step_get h1 s]
    simp only [val, List.map_cons, List.take_succ_cons, List.sum_cons, forgetStep]
    ring

theorem run_prefix : ∀ (w : List F14.Step) (b : SideLengths) (n i : ℕ), i ≤ n → (runLengths b (w.take n)).isSome → (runLengths b (w.take i)).isSome
  | w, b, n, 0, _, _ => by simp [runLengths]
  | [], b, n, i + 1, _, _ => by simp [runLengths]
  | a :: w, b, 0, i + 1, h, _ => by omega
  | a :: w, b, n + 1, i + 1, h, h' => by
    simp only [List.take_succ_cons, runLengths] at h' ⊢
    cases hl : lengthStep b a with
    | none => rw [hl] at h'; simp at h'
    | some d => rw [hl] at h'; exact run_prefix w d n i (by omega) h'

/-- **The low of a side.** -/
theorem low_deep {w : List F14.Step} {b : SideLengths} {n : ℕ} (h : (runLengths b (w.take n)).isSome) (s : F14.Side) :
    (lowOf b w n s : ℤ) = - deep (w.map forgetStep) n s := by
  obtain ⟨k1, k2, k3⟩ := kept_spec w b b n (fun _ => le_rfl) s
  have key : ((kept b b w n).get s : ℤ) = b.get s + deep (w.map forgetStep) n s := by
    apply le_antisymm
    · have : ((kept b b w n).get s : ℤ) - b.get s ≤ deep (w.map forgetStep) n s := Finset.le_inf' _ _ fun i hi => by
        have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (run_prefix w b n i hi' h)
        have h1 := k2 i hi' c hc
        have h2 := run_get w b i hc s
        omega
      omega
    · have low : ∀ i ≤ n, deep (w.map forgetStep) n s ≤ val (w.map forgetStep) i s := fun i hi =>
        Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      rcases k3 with h1 | ⟨i, hi, c, hc, h1⟩
      · have := low 0 (Nat.zero_le _)
        simp only [val, List.take_zero, List.map_nil, List.sum_nil] at this
        omega
      · have h2 := run_get w b i hc s
        have := low i hi
        omega
  unfold lowOf
  omega

/-- **The landing of a bridge.** -/
theorem land_val {w : List F14.Step} {b : SideLengths} {n : ℕ} (h : (runLengths b (w.take n)).isSome) {s : F14.Side} {j : ℕ}
    (hn : w[n]? = some (.bridge s j)) : landOf b w n j s = - val (w.map forgetStep) (n + 1) s - 2 := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
  have h1 := run_get w b n hc s
  have h2 := val_succ (w.map forgetStep) n s (z := forgetStep (.bridge s j)) (by rw [List.getElem?_map, hn]; rfl)
  simp only [forgetStep, F14.Step.side, F14.Step.increment, ite_true] at h2
  unfold landOf
  rw [hc]
  simp only [Option.map_some, Option.getD_some]
  omega

end CriticalFK.P2124
