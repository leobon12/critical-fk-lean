import CriticalFK.P84GlueFace
import CriticalFK.S03DefsGluing

/-! Ranks in a rooted ring word, and the ring data with two periodic boundary lists. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P84
open Equiv S03

def rk {m : ℕ} (w : Fin m → Bool) (n : ℕ) (b : Bool) : ℕ :=
  (Finset.univ.filter (fun j : Fin m => j.val < n ∧ w j = b)).card

theorem rk_zero {m : ℕ} (w : Fin m → Bool) (b : Bool) : rk w 0 b = 0 := by simp [rk]

theorem rk_succ {m : ℕ} (w : Fin m → Bool) (i : Fin m) (b : Bool) :
    rk w (i.val+1) b = rk w i.val b + if w i = b then 1 else 0 := by
  unfold rk
  split_ifs with h
  · have he : Finset.univ.filter (fun j : Fin m => j.val < i.val+1 ∧ w j = b) =
        insert i (Finset.univ.filter (fun j : Fin m => j.val < i.val ∧ w j = b)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hj : j = i
        · exact Or.inl hj
        · exact Or.inr ⟨by have : j.val ≠ i.val := fun h => hj (Fin.ext h); omega, h2⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨by omega, h⟩
        · exact ⟨by omega, h2⟩
    rw [he, Finset.card_insert_of_notMem (by simp)]
  · rw [add_zero]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      have : j.val ≠ i.val := fun h' => h (by rw [← Fin.ext h']; exact h2)
      exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩

theorem rk_all {m : ℕ} (w : Fin m → Bool) (b : Bool) :
    rk w m b = (Finset.univ.filter (fun j => w j = b)).card := by
  unfold rk; congr 1; ext j; simp

theorem rk_mono {m : ℕ} (w : Fin m → Bool) (b : Bool) {n n' : ℕ} (h : n ≤ n') :
    rk w n b ≤ rk w n' b := by
  apply Finset.card_le_card
  intro j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun ⟨h1, h2⟩ => ⟨by omega, h2⟩

theorem word_false {k l : ℕ} (w : RingWord k l) :
    (Finset.univ.filter (fun i => w.val i = false)).card = l := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (k+l))))
    (fun i => w.val i = true)
  simp only [Bool.not_eq_true] at h
  rw [w.property, Finset.card_univ, Fintype.card_fin] at h
  omega

/-- The total number of letters of one color. -/
abbrev tot (k l : ℕ) (b : Bool) : ℕ := if b then k else l

theorem tot_t (k l : ℕ) : tot k l true = k := rfl
theorem tot_f (k l : ℕ) : tot k l false = l := rfl

theorem rk_tot {k l : ℕ} (w : RingWord k l) (b : Bool) : rk w.val (k+l) b = tot k l b := by
  rw [rk_all]
  cases b
  · exact word_false w
  · exact w.property

theorem rk_lt {k l : ℕ} (w : RingWord k l) (i : Fin (k+l)) (b : Bool) (h : w.val i = b) :
    rk w.val i.val b < tot k l b := by
  have h1 := rk_succ w.val i b
  rw [ite_eq_left h] at h1
  have h2 := rk_mono w.val b (n := i.val+1) (n' := k+l) (by omega)
  rw [rk_tot] at h2
  omega

theorem rk_le {k l : ℕ} (w : RingWord k l) (i : Fin (k+l)) (b : Bool) :
    rk w.val i.val b ≤ tot k l b := by
  rw [← rk_tot w b]
  exact rk_mono w.val b (by omega)

theorem rk_inj {m : ℕ} (w : Fin m → Bool) (b : Bool) {i j : Fin m} (hi : w i = b) (hj : w j = b)
    (h : rk w i.val b = rk w j.val b) : i = j := by
  have key : ∀ i j : Fin m, w i = b → i.val < j.val → rk w i.val b < rk w j.val b := by
    intro i j hi hij
    have h1 := rk_succ w i b
    rw [ite_eq_left hi] at h1
    have h2 := rk_mono w b (n := i.val+1) (n' := j.val) (by omega)
    omega
  rcases lt_trichotomy i.val j.val with h' | h' | h'
  · have := key i j hi h'; omega
  · exact Fin.ext h'
  · have := key j i hj h'; omega

/-- Advancing in the cyclic word: the rank increases, or returns to zero at the total. -/
theorem rk_next {k l : ℕ} (w : RingWord k l) (i : Fin (k+l)) (b : Bool) :
    rk w.val (cyclicNext i).val b = rk w.val i.val b + (if w.val i = b then 1 else 0) ∨
      (rk w.val (cyclicNext i).val b = 0 ∧
        rk w.val i.val b + (if w.val i = b then 1 else 0) = tot k l b) := by
  rw [← rk_succ]
  by_cases h : i.val + 1 = k + l
  · right
    have h0 : (cyclicNext i).val = 0 := by
      change (i.val+1) % (k+l) = 0
      rw [h, Nat.mod_self]
    rw [h0, h, rk_zero]
    exact ⟨rfl, rk_tot w b⟩
  · left
    have h0 : (cyclicNext i).val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h0]

theorem next_prev {m : ℕ} (i : Fin m) : cyclicNext (cyclicPrev i) = i := by
  apply Fin.ext
  change ((i.val+m-1) % m + 1) % m = i.val
  have := i.isLt
  rw [Nat.mod_add_mod, show i.val + m - 1 + 1 = i.val + m by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt this]

theorem prev_next {m : ℕ} (i : Fin m) : cyclicPrev (cyclicNext i) = i := by
  apply Fin.ext
  change ((i.val+1) % m + m - 1) % m = i.val
  have := i.isLt
  by_cases h : i.val + 1 = m
  · rw [h, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (show i.val+1 < m by omega), show i.val + 1 + m - 1 = i.val + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt this]

def cycP (m : ℕ) : Perm (Fin m) := ⟨cyclicNext, cyclicPrev, prev_next, next_prev⟩

theorem cycP_iter {m : ℕ} (i : Fin m) (n : ℕ) : ((cycP m ^ n) i).val = (i.val + n) % m := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    change (((cycP m ^ n) i).val + 1) % m = _
    rw [ih, Nat.mod_add_mod, add_assoc]

theorem cycP_trans {m : ℕ} (i j : Fin m) : (cycP m).SameCycle i j := by
  refine ⟨(j.val + m - i.val : ℕ), ?_⟩
  rw [zpow_natCast]
  apply Fin.ext
  rw [cycP_iter, show i.val + (j.val + m - i.val) = j.val + m by have := i.isLt; omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

/-- Two periodic boundary lists; a list without letters is only required to be constant. -/
structure Lists (k l : ℕ) {R : Type} (p : Perm R) (β γ : ℕ → R) : Prop where
  bstep : 0 < k → ∀ n, p (β n) = β (n+1)
  bper : ∀ n, β (n+k) = β n
  bconst : k = 0 → ∀ n, β n = β 0
  binj : ∀ n < k, ∀ n' < k, β n = β n' → n = n'
  gstep : 0 < l → ∀ n, p (γ n) = γ (n+1)
  gper : ∀ n, γ (n+l) = γ n
  gconst : l = 0 → ∀ n, γ n = γ 0
  ginj : ∀ n < l, ∀ n' < l, γ n = γ n' → n = n'
  disj : 0 < k → 0 < l → ∀ n n', β n ≠ γ n'

def wordRing {k l : ℕ} (w : RingWord k l) {R : Type} (a p : Perm R) (β γ : ℕ → R)
    (h : Lists k l p β γ) : RingData R (Fin (k+l)) where
  a := a
  p := p
  s := cycP (k+l)
  w := w.val
  base i := if w.val i then β (rk w.val i.val true) else γ ((l - rk w.val i.val false) % l)
  inj := by
    intro i j hij
    have pos : ∀ i, w.val i = true → 0 < k := fun i hi => (Nat.zero_le _).trans_lt (rk_lt w i true hi)
    have pos' : ∀ i, w.val i = false → 0 < l :=
      fun i hi => (Nat.zero_le _).trans_lt (rk_lt w i false hi)
    cases hi : w.val i <;> cases hj : w.val j <;> simp only [hi, hj, Bool.false_eq_true, ↓reduceIte] at hij
    · have h1 : rk w.val i.val false < l := rk_lt w i false hi
      have h2 : rk w.val j.val false < l := rk_lt w j false hj
      have hl := pos' i hi
      have h3 := h.ginj _ (Nat.mod_lt _ hl) _ (Nat.mod_lt _ hl) hij
      refine rk_inj w.val false hi hj ?_
      have key : ∀ x < l, (l - x) % l = if x = 0 then 0 else l - x := by
        intro x hx
        split_ifs with h0
        · subst h0; simp
        · exact Nat.mod_eq_of_lt (by omega)
      rw [key _ h1, key _ h2] at h3
      split_ifs at h3 <;> omega
    · exact (h.disj (pos j hj) (pos' i hi) _ _ hij.symm).elim
    · exact (h.disj (pos i hi) (pos' j hj) _ _ hij).elim
    · exact rk_inj w.val true hi hj (h.binj _ (rk_lt w i true hi) _ (rk_lt w j true hj) hij)
  b i := β (rk w.val i.val true)
  r i := γ (l + 1 - rk w.val i.val false)
  b_true i hi := by
    refine ⟨by simp [hi], ?_⟩
    have hk : 0 < k := (Nat.zero_le _).trans_lt (rk_lt w i true hi)
    simp only [hi, ↓reduceIte]
    rw [h.bstep hk]
    rcases rk_next w i true with h1 | ⟨h1, h2⟩
    · rw [ite_eq_left hi] at h1
      exact congrArg β h1
    · rw [ite_eq_left hi] at h2
      change β (rk w.val (cyclicNext i).val true) = _
      rw [h1, h2, tot_t]
      simpa using (h.bper 0).symm
  b_false i hi := by
    change β (rk w.val (cyclicNext i).val true) = _
    rcases rk_next w i true with h1 | ⟨h1, h2⟩
    · rw [h1]; simp [hi]
    · simp only [hi, Bool.false_eq_true, ↓reduceIte, add_zero] at h2
      rw [h1, h2, tot_t]
      simpa using (h.bper 0).symm
  r_false i hi := by
    have hl : rk w.val i.val false < l := rk_lt w i false hi
    have hm : γ ((l - rk w.val i.val false) % l) = γ (l - rk w.val i.val false) := by
      by_cases h0 : rk w.val i.val false = 0
      · rw [h0]; simpa using (h.gper 0).symm
      · rw [Nat.mod_eq_of_lt (by omega)]
    simp only [hi, Bool.false_eq_true, ↓reduceIte, hm]
    refine ⟨?_, ?_⟩
    · change γ (l + 1 - rk w.val (cyclicNext i).val false) = _
      rcases rk_next w i false with h1 | ⟨h1, h2⟩
      · rw [h1]; simp only [hi, ↓reduceIte]; congr 1; omega
      · simp only [hi, ↓reduceIte, tot_f] at h2
        rw [h1, show l - rk w.val i.val false = 1 by omega, Nat.sub_zero, add_comm]
        exact h.gper 1
    · rw [h.gstep (by omega)]; congr 1; omega
  r_true i hi := by
    change γ (l + 1 - rk w.val (cyclicNext i).val false) = _
    rcases rk_next w i false with h1 | ⟨h1, h2⟩
    · rw [h1]; simp [hi]
    · simp only [hi, ↓reduceIte, Bool.true_eq_false, add_zero, tot_f] at h2
      rw [h1, h2, Nat.sub_zero, show l + 1 - l = 1 by omega, add_comm]
      exact h.gper 1
  trans := cycP_trans

theorem word_blue {k l : ℕ} (w : RingWord k l) : (∃ i, w.val i = true) ↔ 0 < k := by
  have h : 0 < (Finset.univ.filter (fun i => w.val i = true)).card ↔ 0 < k := by rw [w.property]
  rw [← h, Finset.card_pos]
  exact ⟨fun ⟨i, h⟩ => ⟨i, by simpa using h⟩, fun ⟨i, h⟩ => ⟨i, by simpa using h⟩⟩

theorem word_red {k l : ℕ} (w : RingWord k l) : (∃ i, w.val i = false) ↔ 0 < l := by
  have h : 0 < (Finset.univ.filter (fun i => w.val i = false)).card ↔ 0 < l := by rw [word_false]
  rw [← h, Finset.card_pos]
  exact ⟨fun ⟨i, h⟩ => ⟨i, by simpa using h⟩, fun ⟨i, h⟩ => ⟨i, by simpa using h⟩⟩

#print axioms wordRing
end CriticalFK.P84
