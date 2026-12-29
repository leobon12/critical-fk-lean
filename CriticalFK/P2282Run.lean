import CriticalFK.P2246Near
import CriticalFK.P2247Ring
import CriticalFK.P1803Birth

/-! P2282: a cyclic word and the next letter of the same colour (`Run`), read from the ranks of the letters (`run_iff`), and neighbours on a cyclic list by their places (`cyc_iff`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2282
open I01 S03 P2052

section word
variable {N : ℕ} {w : Fin N → Bool} {b : Bool} {R : Fin N → ℕ} {T : ℕ}

/-- j is the next letter b after i in the cyclic word w. -/
def Run (w : Fin N → Bool) (b : Bool) (i j : Fin N) : Prop := ∃ m, cyclicNext^[m+1] i = j ∧ w j = b ∧ ∀ l < m, w (cyclicNext^[l+1] i) = !b

theorem iter_val (i : Fin N) (m : ℕ) : (cyclicNext^[m] i).val = (i.val + m) % N := by
  induction m with
  | zero => exact (Nat.mod_eq_of_lt i.isLt).symm
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    change ((cyclicNext^[m] i).val + 1) % N = _
    rw [ih, Nat.mod_add_mod, Nat.add_assoc]

theorem run_exists {i : Fin N} (hi : w i = b) : ∃ j, Run w b i j := by
  have hN : 0 < N := Nat.zero_lt_of_lt i.isLt
  have h : ∃ m, w (cyclicNext^[m+1] i) = b := ⟨N-1, by
    rw [show cyclicNext^[N-1+1] i = i from Fin.ext (by rw [iter_val, Nat.sub_add_cancel hN, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])]; exact hi⟩
  exact ⟨_, Nat.find h, rfl, Nat.find_spec h, fun l hl => by have := Nat.find_min h hl; revert this; cases w (cyclicNext^[l+1] i) <;> cases b <;> simp⟩

theorem run_rank (H : P1646.Ranks w b R T) {i j : Fin N} (hi : w i = b) (h : Run w b i j) : R j = (R i + 1) % T := by
  obtain ⟨m, h1, hj, h2⟩ := h
  have li := H.lt i hi
  have lj := H.lt j hj
  have hv := iter_val i (m+1)
  rw [h1] at hv
  -- a letter b which is reached after q steps is not reached before j
  have key : ∀ q k, 0 < q → cyclicNext^[q] i = k → w k = b → m + 1 ≤ q := fun q k h0 hq hk => by
    by_contra hlt
    obtain ⟨l, rfl⟩ : ∃ l, q = l + 1 := ⟨q-1, by omega⟩
    have := h2 l (by omega)
    rw [hq, hk] at this; cases b <;> simp at this
  have iN := i.isLt
  rcases Nat.lt_or_ge (R i + 1) T with hT | hT
  · obtain ⟨k, k1, k2⟩ := H.surj _ hT
    have hik : i.val < k.val := by
      by_contra hn
      rcases (not_lt.1 hn).eq_or_lt with e | e
      · rw [Fin.ext e] at k2; omega
      · have := H.mono k i k1 hi e; omega
    have kN := k.isLt
    have := key (k.val - i.val) k (by omega) (Fin.ext (by rw [iter_val, Nat.add_sub_cancel' hik.le, Nat.mod_eq_of_lt kN])) k1
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    rw [Nat.mod_eq_of_lt hT]
    rcases (show j.val ≤ k.val by omega).eq_or_lt with e | e
    · rw [Fin.ext e]; exact k2
    · have a1 := H.mono j k hj k1 e
      have a2 := H.mono i j hi hj (Fin.lt_def.2 (by omega))
      omega
  · obtain ⟨k, k1, k2⟩ := H.surj 0 (by omega)
    have hki : k.val ≤ i.val := by
      by_contra hn
      have := H.mono i k hi k1 (Fin.lt_def.2 (not_le.1 hn)); omega
    have := key (N - i.val + k.val) k (by omega) (Fin.ext (by
      rw [iter_val, show i.val + (N - i.val + k.val) = k.val + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])) k1
    rw [show R i + 1 = T by omega, Nat.mod_self]
    rcases Nat.lt_or_ge (i.val + (m+1)) N with h3 | h3
    · rw [Nat.mod_eq_of_lt h3] at hv
      have := H.mono i j hi hj (Fin.lt_def.2 (by omega)); omega
    · rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega)] at hv
      rcases (show j.val ≤ k.val by omega).eq_or_lt with e | e
      · rw [Fin.ext e]; exact k2
      · have := H.mono j k hj k1 e; omega

/-- **The next letter b by its rank.** -/
theorem run_iff (H : P1646.Ranks w b R T) {i j : Fin N} (hi : w i = b) (hj : w j = b) : Run w b i j ↔ R j = (R i + 1) % T := by
  refine ⟨run_rank H hi, fun h => ?_⟩
  obtain ⟨k, hk⟩ := run_exists hi
  have hkb : w k = b := by obtain ⟨-, -, h, -⟩ := hk; exact h
  rwa [P1343.ranks_inj H hj hkb (h.trans (run_rank H hi hk).symm)]
end word

theorem cyc_iff {l : List ℕ} (hl : l.Nodup) {r s : ℕ} (hr : r < l.length) (hs : s < l.length) :
    Cyc l (l[r]?.getD 0) (l[s]?.getD 0) ↔ s = (r + 1) % l.length := by
  have e {r} (h : r < l.length) : l[r]? = some (l[r]?.getD 0) := by rw [List.getElem?_eq_getElem h]; rfl
  constructor
  · rintro ⟨i, h1, h2⟩
    obtain rfl := place_eq hl h1 (e hr)
    exact place_eq hl (e hs) h2
  · rintro rfl
    exact ⟨r, e hr, e hs⟩

/-- Places which are counted backwards. -/
theorem back_step {T r s : ℕ} (hr : r < T) (hs : s < T) : (T - r) % T = ((T - s) % T + 1) % T ↔ s = (r + 1) % T := by
  have m {x} (h : x < T) (h0 : x ≠ 0) : (T - x) % T = T - x := Nat.mod_eq_of_lt (by omega)
  have z : (T - 0) % T = 0 := by rw [Nat.sub_zero, Nat.mod_self]
  have n {x} (h : x + 1 < T) : (x + 1) % T = x + 1 := Nat.mod_eq_of_lt h
  have e : (T - 1 + 1) % T = 0 := by rw [show T - 1 + 1 = T by omega, Nat.mod_self]
  rcases Nat.lt_or_ge 1 T with hT | hT
  swap
  · obtain rfl : T = 1 := by omega
    simp only [Nat.mod_one, true_iff]; omega
  have o : (0 + 1) % T = 1 := n (by omega)
  rcases Nat.eq_zero_or_pos s with rfl | h1
  · rw [z, o]
    rcases Nat.eq_zero_or_pos r with rfl | h2
    · rw [z, o]
    · rw [m hr h2.ne']
      rcases Nat.lt_or_ge (r+1) T with h3 | h3
      · rw [n h3]; omega
      · obtain rfl : r = T - 1 := by omega
        rw [e]; omega
  · rw [m hs h1.ne']
    rcases Nat.eq_zero_or_pos r with rfl | h2
    · rw [z, o]
      rcases Nat.eq_or_lt_of_le h1 with h3 | h3
      · rw [show T - s + 1 = T - 1 + 1 by omega, e]; omega
      · rw [n (by omega)]; omega
    · rw [m hr h2.ne']
      have h4 : (T - s + 1) % T = if s = 1 then 0 else T - s + 1 := by
        split_ifs with h3
        · rw [h3, e]
        · exact n (by omega)
      rw [h4]
      rcases Nat.lt_or_ge (r+1) T with h3 | h3
      · rw [n h3]; split_ifs <;> omega
      · obtain rfl : r = T - 1 := by omega
        rw [e]; split_ifs <;> omega
end CriticalFK.P2282
