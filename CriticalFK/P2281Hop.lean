import CriticalFK.P2246Near
import CriticalFK.P2247Base

/-! P2281 (doors of a ring), letters and lists. `Hop w o j i`: i is the next letter of the kind o after j on a ring with the letters w. `hop_count`: its number. `cyc_app`: neighbours on a rim X ++ T. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2281
open I01 S03 P1856 P2051 P2052 P490

section hop
variable {N : ℕ}

/-- i is the next letter of the kind o after j. -/
inductive Hop (w : Fin N → Bool) (o : Bool) : Fin N → Fin N → Prop
  | one {j} : w (cyclicNext j) = o → Hop w o j (cyclicNext j)
  | more {j i} : w (cyclicNext j) = !o → Hop w o (cyclicNext j) i → Hop w o j i

theorem Hop.kind {w : Fin N → Bool} {o j i} (h : Hop w o j i) : w i = o := by
  induction h with
  | one h => exact h
  | more _ _ ih => exact ih

theorem next_val (i : Fin N) : (cyclicNext i).val = (i.val + 1) % N := rfl

theorem next_prev (i : Fin N) : cyclicNext (cyclicPrev i) = i := by
  apply Fin.ext
  change ((i.val + N - 1) % N + 1) % N = i.val
  have := i.isLt
  rw [Nat.mod_add_mod, show i.val + N - 1 + 1 = i.val + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt this]

theorem iter_val (n : ℕ) (j : Fin N) : (cyclicNext^[n] j).val = (j.val + n) % N := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ n ih => rw [Function.iterate_succ_apply', next_val, ih, Nat.mod_add_mod, Nat.add_assoc]

theorem reach (j l : Fin N) : ∃ n, cyclicNext^[n] j = l := by
  refine ⟨l.val + N - j.val, Fin.ext ?_⟩
  have := j.isLt; have := l.isLt
  rw [iter_val, show j.val + (l.val + N - j.val) = l.val + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt l.isLt]

theorem hop_exists {w : Fin N → Bool} {o : Bool} {l} (h : w l = o) (j : Fin N) : ∃ i, Hop w o j i := by
  obtain ⟨n, hn⟩ := reach (cyclicNext j) l
  induction n generalizing j with
  | zero => obtain rfl : cyclicNext j = l := hn; exact ⟨_, .one h⟩
  | succ n ih =>
    by_cases h1 : w (cyclicNext j) = o
    · exact ⟨_, .one h1⟩
    · obtain ⟨i, hi⟩ := ih (cyclicNext j) (by rw [← hn, Function.iterate_succ_apply])
      exact ⟨i, .more (by revert h1; cases w (cyclicNext j) <;> cases o <;> simp) hi⟩

/-- The number of the next letter. -/
theorem hop_count {W : List Bool} {o : Bool} {j i : Fin W.length} (h : Hop (fun i => W[i]) o j i) : ct W o i.val ≡ ct W o j.val + (if W[j] = o then 1 else 0) [MOD ct W o W.length] := by
  have key (j : Fin W.length) : ct W o (cyclicNext j).val ≡ ct W o j.val + (if W[j] = o then 1 else 0) [MOD ct W o W.length] := by
    rw [← ct_succ, next_val]
    rcases (Nat.succ_le_of_lt j.isLt).eq_or_lt with h | h
    · have h : j.val + 1 = W.length := h
      rw [h, Nat.mod_self, ct_zero]
      exact (Nat.modEq_zero_iff_dvd.2 dvd_rfl).symm
    · rw [Nat.mod_eq_of_lt h]
  induction h with
  | @one j _ => exact key j
  | @more j i h1 _ ih =>
    have h1 : W[cyclicNext j] = !o := h1
    rw [h1, ite_eq_right (by cases o <;> simp), Nat.add_zero] at ih
    exact ih.trans (key j)
end hop

section lists
theorem cyc_rot {l l' : List ℕ} (h : l ~r l') {v w} (hc : Cyc l v w) : Cyc l' v w := by
  obtain ⟨n, hn⟩ := h.symm
  exact cyc_rotate (r := n) (hn.symm ▸ hc)

theorem cyc_last {l : List ℕ} {v w} (h1 : l[l.length - 1]? = some v) (h2 : l[0]? = some w) : Cyc l v w := by
  have := (List.getElem?_eq_some_iff.1 h2).1
  exact ⟨_, h1, by rw [Nat.sub_add_cancel this, Nat.mod_self]; exact h2⟩

theorem cyc_cases {l : List ℕ} {v w} (h : Cyc l v w) : (∃ i, l[i]? = some v ∧ l[i+1]? = some w) ∨ (l[l.length - 1]? = some v ∧ l[0]? = some w) := by
  obtain ⟨i, h1, h2⟩ := h
  have hi := (List.getElem?_eq_some_iff.1 h1).1
  rcases (Nat.succ_le_of_lt hi).eq_or_lt with h | h
  · have h : i + 1 = l.length := h
    rw [h, Nat.mod_self] at h2
    exact .inr ⟨by rw [← h]; exact h1, h2⟩
  · rw [Nat.mod_eq_of_lt h] at h2
    exact .inl ⟨i, h1, h2⟩

variable {a : ℕ} {X T : List ℕ}

theorem cyc_head {w} (h : T[0]? = some w) : Cyc (a :: T) a w := cyc_step (i := 0) rfl h
theorem cyc_tail {v} (h : T[T.length - 1]? = some v) : Cyc (a :: T) v a := by
  have h1 := (List.getElem?_eq_some_iff.1 h).1
  refine cyc_last ?_ rfl
  rw [List.length_cons, Nat.add_sub_cancel, show T.length = (T.length - 1) + 1 by omega, List.getElem?_cons_succ]
  exact h
theorem head_cyc (hn : (a :: T).Nodup) (hT : T ≠ []) {w} (h : Cyc (a :: T) a w) : T[0]? = some w := by
  have h0 := List.length_pos_iff.2 hT
  rw [← cyc_right hn (cyc_head (List.getElem?_eq_getElem h0)) h]; exact List.getElem?_eq_getElem h0
theorem tail_cyc (hn : (a :: T).Nodup) (hT : T ≠ []) {v} (h : Cyc (a :: T) v a) : T[T.length - 1]? = some v := by
  have h0 := List.length_pos_iff.2 hT
  have h1 : T.length - 1 < T.length := by omega
  rw [← cyc_left hn (cyc_tail (List.getElem?_eq_getElem h1)) h]; exact List.getElem?_eq_getElem h1

theorem app_last (hT : T ≠ []) {v} : (X ++ T)[(X ++ T).length - 1]? = some v ↔ T[T.length - 1]? = some v := by
  have h0 := List.length_pos_iff.2 hT
  rw [List.length_append, List.getElem?_append_right (by omega), show X.length + T.length - 1 - X.length = T.length - 1 by omega]

/-- Neighbours on a rim of new labels X and old labels T, where a :: T was the rim before. -/
theorem cyc_app (hT : T ≠ []) {v w} (h : Cyc (X ++ T) v w) : (∃ c, X[c]? = some v ∧ X[c+1]? = some w) ∨ (∃ c, c + 1 = X.length ∧ X[c]? = some v ∧ Cyc (a :: T) a w) ∨
    (X[0]? = some w ∧ Cyc (a :: T) v a) ∨ (X = [] ∧ Cyc (a :: T) v a ∧ Cyc (a :: T) a w) ∨ Cyc (a :: T) v w := by
  have h0 := List.length_pos_iff.2 hT
  rcases cyc_cases h with ⟨i, h1, h2⟩ | ⟨h1, h2⟩
  · rcases lt_trichotomy (i + 1) X.length with h | h | h
    · rw [List.getElem?_append_left (by omega)] at h1 h2
      exact .inl ⟨i, h1, h2⟩
    · rw [List.getElem?_append_left (by omega)] at h1
      rw [List.getElem?_append_right h.ge, h, Nat.sub_self] at h2
      exact .inr (.inl ⟨i, h, h1, cyc_head h2⟩)
    · rw [List.getElem?_append_right (by omega)] at h1 h2
      refine .inr (.inr (.inr (.inr (cyc_step (i := i - X.length + 1) h1 ?_))))
      rw [List.getElem?_cons_succ, show i - X.length + 1 = i + 1 - X.length by omega]; exact h2
  · rw [app_last hT] at h1
    rcases X.eq_nil_or_concat with rfl | ⟨Y, b, rfl⟩
    · exact .inr (.inr (.inr (.inl ⟨rfl, cyc_tail h1, cyc_head h2⟩)))
    · rw [List.getElem?_append_left (by simp)] at h2
      exact .inr (.inr (.inl ⟨h2, cyc_tail h1⟩))

theorem app_new {c v w} (h1 : X[c]? = some v) (h2 : X[c+1]? = some w) : Cyc (X ++ T) v w := by
  refine cyc_step (i := c) ?_ ?_
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1]; exact h1
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1]; exact h2
theorem app_right (hn : (a :: T).Nodup) (hT : T ≠ []) {c v w} (hc : c + 1 = X.length) (h1 : X[c]? = some v) (h2 : Cyc (a :: T) a w) : Cyc (X ++ T) v w := by
  refine cyc_step (i := c) ?_ ?_
  · rw [List.getElem?_append_left (by omega)]; exact h1
  · rw [List.getElem?_append_right hc.ge, hc, Nat.sub_self]; exact head_cyc hn hT h2
theorem app_left (hn : (a :: T).Nodup) (hT : T ≠ []) {v w} (h1 : X[0]? = some w) (h2 : Cyc (a :: T) v a) : Cyc (X ++ T) v w := by
  refine cyc_last ((app_last hT).2 (tail_cyc hn hT h2)) ?_
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1]; exact h1
theorem app_none (hn : (a :: T).Nodup) (hT : T ≠ []) {v w} (h1 : Cyc (a :: T) v a) (h2 : Cyc (a :: T) a w) : Cyc T v w :=
  cyc_last (tail_cyc hn hT h1) (head_cyc hn hT h2)
end lists
end CriticalFK.P2281
