import CriticalFK.P1647Track

/-! P2265, part 2, one sample. `Nice V w R`: for any two places k, k' of a list with the numbers d, d' in S (`R k d`): d' - d = ± (k' - k) + o with o in V, and if o ≠ 0 then o and d' - d are both at least w.
From the rim of a caller to the lists of its two sides at any later time (`side_nice`: the slots with the target; `lst_nice`: also the active slot). -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2265
open I01 S08 S03 P799 P961 P965 P872 P1647

def Nice (V : ℤ → Prop) (w : ℤ) (R : ℤ → ℤ → Prop) : Prop :=
  ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ ∀ k d k' d', R k d → R k' d' → ∃ o, V o ∧ d' - d = τ * (k' - k) + o ∧ (o = 0 ∨ (w ≤ |o| ∧ w ≤ |d' - d|))

theorem Nice.mono {V V' : ℤ → Prop} {w w' : ℤ} {R R' : ℤ → ℤ → Prop} (h : Nice V w R) (hV : ∀ o, V o → V' o) (hw : w' ≤ w) (hR : ∀ k d, R' k d → R k d) : Nice V' w' R' := by
  obtain ⟨τ, t, h⟩ := h
  refine ⟨τ, t, fun k d k' d' a b => ?_⟩
  obtain ⟨o, h1, h2, h3⟩ := h k d k' d' (hR _ _ a) (hR _ _ b)
  exact ⟨o, hV o h1, h2, h3.imp id fun h => ⟨hw.trans h.1, hw.trans h.2⟩⟩

/-- The entry of height k of the side s, or the target (height -1), has the number d. -/
def Slot (b : SlotFrame) (s : F14.Side) (S : List (ℕ × ℕ)) (k d : ℤ) : Prop := (k = -1 ∧ Has S b.target d) ∨ Rel (b.sideList s) S k d

/-- Also the active slot, on the top of the side. -/
def Lst (b : SlotFrame) (s : F14.Side) (S : List (ℕ × ℕ)) (k d : ℤ) : Prop := Slot b s S k d ∨ (k = (b.sideList s).length ∧ Has S b.active d)

/-- The unrolled rim at the start, the target at 0; the active slot is seen at both ends. -/
def At0 (b : SlotFrame) (S : List (ℕ × ℕ)) (X d : ℤ) : Prop := ∃ s k, X = dir s * (1 + k) ∧ Lst b s S k d

theorem slot_range {b : SlotFrame} {s S k d} (h : Slot b s S k d) : -1 ≤ k ∧ k < (b.sideList s).length := by
  rcases h with ⟨rfl, -⟩ | h
  · omega
  · obtain ⟨q, rfl, h⟩ := h.nat; omega

variable {x : PalmSample} {n : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)} {S : List (ℕ × ℕ)} {V : ℤ → Prop} {w : ℤ}

/-- Places on the rim. -/
theorem at0_rim {B : List ℕ} {z} (R : Rim x n B z) {X d : ℤ} (h : At0 z.frame S X d) : ∃ q i : ℤ, Rel B S q d ∧ 0 ≤ q ∧ q < rimLen x n ∧ q = targetAt x n + X + i * rimLen x n := by
  have hl := R.len
  have fin : ∀ {q i : ℤ}, Rel B S q d → q = targetAt x n + X + i * rimLen x n → ∃ q i : ℤ, Rel B S q d ∧ 0 ≤ q ∧ q < rimLen x n ∧ q = targetAt x n + X + i * rimLen x n := fun {q i} a b => by
    obtain ⟨q', h1, h2⟩ := a.nat
    exact ⟨q, i, a, by omega, by omega, b⟩
  obtain ⟨s, k, rfl, (⟨rfl, h⟩ | h) | ⟨rfl, h⟩⟩ := h
  · exact fin (i := 0) ((R.start_target d).1 h) (by ring)
  · obtain ⟨⟨h | h | h, -⟩, -⟩ := (R.start_side s k d).1 h
    · exact fin (i := 0) h (by cases s <;> simp only [pos, dir] <;> ring)
    · exact fin (i := 1) h (by cases s <;> simp only [pos, dir] <;> ring)
    · exact fin (i := -1) h (by cases s <;> simp only [pos, dir] <;> ring)
  · have h1 := (R.start_active d).1 h
    have per := R.per
    have e1 := sideLen_eq R.state .left
    have e2 := sideLen_eq R.state .right
    rcases R.tgt with t | t <;> cases s
    · exact fin (i := 0) h1 (by simp only [dir]; omega)
    · exact fin (i := -1) h1 (by simp only [dir]; omega)
    · exact fin (i := 1) h1 (by simp only [dir]; omega)
    · exact fin (i := 0) h1 (by simp only [dir]; omega)

/-- The relation of the numbers to the unrolled rim: offsets of V and at most one more turn around the rim. -/
def Turn (x : PalmSample) (n : S12.Address) (V : ℤ → Prop) (w : ℤ) (R : ℤ → ℤ → Prop) : Prop :=
  ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ ∀ X d X' d', R X d → R X' d' → |X' - X| < rimLen x n →
    ∃ o e, V o ∧ (e = 0 ∨ e = 1 ∨ e = -1) ∧ d' - d = τ * (X' - X) + o + e * rimLen x n ∧ (o = 0 ∨ (w ≤ |o| ∧ w ≤ |d' - d|))

theorem small_turn {N i a : ℤ} (h : |a| < 2 * N) (e : a = i * N) : i = 0 ∨ i = 1 ∨ i = -1 := by
  subst e
  have hN : 0 < N := by have := abs_nonneg (i * N); omega
  rw [abs_mul, abs_of_pos hN] at h
  have := lt_of_mul_lt_mul_right h hN.le
  rw [abs_lt] at this
  omega

/-- From a rim which was cut off. -/
theorem turn_kid {B : List ℕ} {z} (R : Rim x n B z) (h : Nice V w (Rel B S)) : Turn x n V w (At0 z.frame S) := by
  obtain ⟨τ, t, h⟩ := h
  refine ⟨τ, t, fun X d X' d' a b hX => ?_⟩
  obtain ⟨q, i, h1, h2, h3, h4⟩ := at0_rim R a
  obtain ⟨q', i', h1', h2', h3', h4'⟩ := at0_rim R b
  obtain ⟨o, k1, k2, k3⟩ := h _ _ _ _ h1 h1'
  rw [abs_lt] at hX
  have e1 : (q' - q) - (X' - X) = (i' - i) * rimLen x n := by rw [h4, h4']; ring
  refine ⟨o, τ * (i' - i), k1, ?_, by rw [k2]; linear_combination τ * e1, k3⟩
  have := small_turn (abs_lt.2 ⟨by omega, by omega⟩) e1
  rcases t with rfl | rfl <;> omega

/-- From the rim on which the labels were made. -/
theorem turn_root {B : List ℕ} {z} (R : Rim x n B z) (h : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ ∀ k d k' d', Rel B S k d → Rel B S k' d' → |d' - d| < rimLen x n ∧ ∃ i, d' - d = τ * (k' - k) + i * rimLen x n) (w : ℤ) :
    Turn x n (fun o => o = 0) w (At0 z.frame S) := by
  obtain ⟨τ, t, h⟩ := h
  refine ⟨τ, t, fun X d X' d' a b hX => ?_⟩
  obtain ⟨q, i, h1, h2, h3, h4⟩ := at0_rim R a
  obtain ⟨q', i', h1', h2', h3', h4'⟩ := at0_rim R b
  obtain ⟨k1, r, k2⟩ := h _ _ _ _ h1 h1'
  have e1 : (d' - d) - τ * (X' - X) = (r + τ * (i' - i)) * rimLen x n := by rw [k2, h4, h4']; ring
  refine ⟨0, r + τ * (i' - i), rfl, ?_, by linear_combination e1, .inl rfl⟩
  rw [abs_lt] at hX k1
  exact small_turn (abs_lt.2 ⟨by rcases t with rfl | rfl <;> omega, by rcases t with rfl | rfl <;> omega⟩) e1

/-- **Two places of one side at the start.** -/
theorem same_side {R : ℤ → ℤ → Prop} (T : Turn x n V w R) {L L' : ℤ} (per : rimLen x n = L + L' + 2) (_hL : 0 ≤ L) (hL' : 0 ≤ L') (hw : w ≤ L')
    (far : ∀ o, V o → ∀ e : ℤ, (e = 1 ∨ e = -1) → w ≤ |o + e * rimLen x n|) (s : F14.Side) :
    ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ (∀ k d k' d', R (dir s * (1 + k)) d → R (dir s * (1 + k')) d' → -1 ≤ k → k ≤ L → -1 ≤ k' → k' ≤ L →
      ∃ o, (∃ o' e, V o' ∧ (e = 0 ∨ e = 1 ∨ e = -1) ∧ o = o' + e * rimLen x n) ∧ d' - d = τ * (k' - k) + o ∧ (o = 0 ∨ (w ≤ |o| ∧ w ≤ |d' - d|))) ∧
      -- places of the two sides
      ∀ k d k' d', R (-dir s * (1 + k)) d → R (dir s * (1 + k')) d' → 0 ≤ k → -1 ≤ k' → k' < L → k < L' →
        ∃ o e, V o ∧ (e = 0 ∨ e = 1 ∨ e = -1) ∧ d' - d = τ * (2 + k + k') + o + e * rimLen x n ∧ (o = 0 ∨ (w ≤ |o| ∧ w ≤ |d' - d|)) := by
  obtain ⟨τ, t, h⟩ := T
  have ds : dir s = 1 ∨ dir s = -1 := by cases s <;> simp [dir]
  refine ⟨τ * dir s, by rcases t with rfl | rfl <;> rcases ds with h | h <;> simp [h], fun k d k' d' a b h1 h2 h3 h4 => ?_, fun k d k' d' a b h1 h2 h3 h4 => ?_⟩
  · obtain ⟨o, e, k1, k2, k3, k4⟩ := h _ _ _ _ a b (by rw [abs_lt]; rcases ds with h | h <;> rw [h] <;> constructor <;> omega)
    have k3' : d' - d = τ * dir s * (k' - k) + (o + e * rimLen x n) := by rw [k3]; ring
    refine ⟨_, ⟨o, e, k1, k2, rfl⟩, k3', ?_⟩
    by_cases he : e = 0
    · subst he; simpa using k4
    · have k2 := k2.resolve_left he
      refine .inr ⟨far o k1 e k2, ?_⟩
      rcases k4 with rfl | k4
      · rw [k3', le_abs]
        rcases k2 with rfl | rfl <;> rcases t with rfl | rfl <;> rcases ds with h | h <;> rw [h] <;> omega
      · exact k4.2
  · obtain ⟨o, e, k1, k2, k3, k4⟩ := h _ _ _ _ a b (by rw [abs_lt]; rcases ds with h | h <;> rw [h] <;> constructor <;> omega)
    exact ⟨o, e, k1, k2, by rw [k3]; ring, k4⟩

section later
variable (hc : mosaicCaller x n = some c) (h0 : 0 < (mosaicTrace x n).length) {B : List ℕ} {z₀ : PeelState (ST1.representative x.2.1.1.1)} (R : Rim x n B z₀)
  (hS : OldBoundary (Lb S) z₀.disk) {l : ℕ} {z : PeelState (ST1.representative x.2.1.1.1)} (hz : mosaicState x n l = some z)
include hc h0 R hS hz

/-- A slot at a later time is the same slot at the start. -/
theorem slot_start {s : F14.Side} {k d : ℤ} (h : Slot z.frame s S k d) : Slot z₀.frame s S k d := by
  rcases h with ⟨h1, h2⟩ | h
  · exact .inl ⟨h1, by rwa [← target_later hc R.state hz]⟩
  · exact .inr ((side_later hc h0 (Nat.zero_le l) R.state hz hS s k d).1 h).1

theorem slot_at0 {s : F14.Side} {k d : ℤ} (h : Slot z.frame s S k d) : At0 z₀.frame S (dir s * (1 + k)) d ∧ -1 ≤ k ∧ k < sideLen x n 0 s := by
  have h1 := slot_start hc h0 R hS hz h
  exact ⟨⟨s, k, rfl, .inl h1⟩, by rw [sideLen_eq R.state]; exact slot_range h1⟩

/-- **The slots of a side with the target.** -/
theorem side_nice (T : Turn x n V w (At0 z₀.frame S)) (hw : ∀ s, w ≤ sideLen x n 0 s)
    (far : ∀ o, V o → ∀ e : ℤ, (e = 1 ∨ e = -1) → w ≤ |o + e * rimLen x n|) (s : F14.Side) :
    Nice (fun o => ∃ o' e, V o' ∧ (e = 0 ∨ e = 1 ∨ e = -1) ∧ o = o' + e * rimLen x n) w (Slot z.frame s S) := by
  obtain ⟨s', per⟩ : ∃ s', rimLen x n = sideLen x n 0 s + sideLen x n 0 s' + 2 := by
    cases s
    · exact ⟨.right, R.per⟩
    · exact ⟨.left, by rw [R.per]; ring⟩
  obtain ⟨τ, t, h, -⟩ := same_side T per (by positivity) (by positivity) (hw s') far s
  refine ⟨τ, t, fun k d k' d' a b => ?_⟩
  obtain ⟨a1, a2, a3⟩ := slot_at0 hc h0 R hS hz a
  obtain ⟨b1, b2, b3⟩ := slot_at0 hc h0 R hS hz b
  exact h k d k' d' a1 b1 a2 a3.le b2 b3.le

/-- **One list of a later state**, also with the active slot. -/
theorem lst_nice (T : Turn x n V w (At0 z₀.frame S)) (one : ∀ v d d', (v, d) ∈ S → (v, d') ∈ S → d = d') (hw : ∀ s, w ≤ sideLen x n 0 s)
    (far : ∀ o, V o → ∀ e : ℤ, (e = 1 ∨ e = -1) → w ≤ |o + e * rimLen x n|)
    (top : 0 < l → ∀ s : F14.Side, (z₀.frame.sideList s)[(z.frame.sideList s).length]? = some z.frame.active → w ≤ sideLen x n l s ∧ w ≤ sideLen x n 0 s - sideLen x n l s ∧
      ∀ o, V o → ∀ e σ : ℤ, (e = 0 ∨ e = 1 ∨ e = -1) → (σ = 1 ∨ σ = -1) → w ≤ |o + e * rimLen x n + σ * (sideLen x n l .left + sideLen x n l .right + 2)|) (s : F14.Side) :
    Nice (fun _ => True) w (Lst z.frame s S) := by
  obtain ⟨s', hs, hd, per, tot⟩ : ∃ s', s' ≠ s ∧ dir s' = -dir s ∧ rimLen x n = sideLen x n 0 s + sideLen x n 0 s' + 2 ∧
      (sideLen x n l .left + sideLen x n l .right + 2 : ℤ) = sideLen x n l s + sideLen x n l s' + 2 := by
    cases s
    · exact ⟨.right, by simp, by simp [dir], R.per, rfl⟩
    · exact ⟨.left, by simp, by simp [dir], by rw [R.per]; ring, by ring⟩
  obtain ⟨τ, t, h, h'⟩ := same_side T per (by positivity) (by positivity) (hw s') far s
  have other : ∀ r, r = s ∨ r = s' := fun r => by cases r <;> cases s <;> cases s' <;> simp at hs ⊢
  have uniq : ∀ {d d' : ℤ} {v : ℕ}, Has S v d → Has S v d' → d = d' := by
    rintro d d' v ⟨e, rfl, h1⟩ ⟨e', rfl, h2⟩; rw [one _ _ _ h1 h2]
  -- the active slot: on the top of this side, or of the other one
  have act : ∀ d, Has S z.frame.active d → (At0 z₀.frame S (dir s * (1 + sideLen x n l s)) d ∧ (sideLen x n l s : ℤ) ≤ sideLen x n 0 s) ∨
      (At0 z₀.frame S (-dir s * (1 + sideLen x n l s')) d ∧ 0 < l ∧ (z₀.frame.sideList s')[(z.frame.sideList s').length]? = some z.frame.active ∧ (sideLen x n l s' : ℤ) < sideLen x n 0 s') := by
    intro d hd'
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · cases R.state.symm.trans hz
      exact .inl ⟨⟨s, _, rfl, .inr ⟨by rw [sideLen_eq hz], hd'⟩⟩, le_rfl⟩
    · obtain ⟨r, r1, r2⟩ := (active_later hc h0 hl R.state hz hS d).1 hd'
      have r3 := (List.getElem?_eq_some_iff.1 r1).1
      rw [← sideLen_eq hz, ← sideLen_eq R.state] at r3
      rcases other r with rfl | rfl
      · exact .inl ⟨⟨r, _, rfl, .inl (.inr r2)⟩, by omega⟩
      · exact .inr ⟨⟨r, _, by rw [hd], .inl (.inr r2)⟩, hl, r1, by omega⟩
  -- an active slot of the other side with a slot of this side
  have mix : ∀ d k' d', At0 z₀.frame S (-dir s * (1 + sideLen x n l s')) d → 0 < l → (z₀.frame.sideList s')[(z.frame.sideList s').length]? = some z.frame.active →
      (sideLen x n l s' : ℤ) < sideLen x n 0 s' → Slot z.frame s S k' d' →
      ∃ o, d' - d = τ * (k' - sideLen x n l s) + o ∧ w ≤ |o| ∧ w ≤ |d' - d| := by
    intro d k' d' a hl r1 r3 b
    obtain ⟨b1, b2, b3⟩ := slot_at0 hc h0 R hS hz b
    obtain ⟨o, e, k1, k2, k3, k4⟩ := h' _ d k' d' a b1 (by positivity) b2 b3 r3
    obtain ⟨j1, j2, j3⟩ := top hl s' r1
    have j3 := j3 o k1 e τ k2 t
    rw [tot] at j3
    refine ⟨o + e * rimLen x n + τ * (sideLen x n l s + sideLen x n l s' + 2), by rw [k3]; ring, j3, ?_⟩
    rcases k4 with rfl | k4
    · rw [k3, le_abs]
      have := Int.natCast_nonneg (sideLen x n l s')
      rcases k2 with rfl | rfl | rfl <;> rcases t with rfl | rfl <;> omega
    · exact k4.2
  refine ⟨τ, t, fun k d k' d' a b => ?_⟩
  have reg : ∀ {k d k' d' : ℤ}, At0 z₀.frame S (dir s * (1 + k)) d → At0 z₀.frame S (dir s * (1 + k')) d' → -1 ≤ k → k ≤ sideLen x n 0 s → -1 ≤ k' → k' ≤ sideLen x n 0 s →
      ∃ o, True ∧ d' - d = τ * (k' - k) + o ∧ (o = 0 ∨ (w ≤ |o| ∧ w ≤ |d' - d|)) := fun a b a2 a3 b2 b3 => by
    obtain ⟨o, -, h1⟩ := h _ _ _ _ a b a2 a3 b2 b3
    exact ⟨o, trivial, h1⟩
  rcases a with a | ⟨rfl, a⟩ <;> rcases b with b | ⟨rfl, b⟩
  · obtain ⟨a1, a2, a3⟩ := slot_at0 hc h0 R hS hz a
    obtain ⟨b1, b2, b3⟩ := slot_at0 hc h0 R hS hz b
    exact reg a1 b1 a2 a3.le b2 b3.le
  · obtain ⟨a1, a2, a3⟩ := slot_at0 hc h0 R hS hz a
    rw [← sideLen_eq hz]
    rcases act _ b with ⟨b1, b2⟩ | ⟨b1, b2, b3, b4⟩
    · exact reg a1 b1 a2 a3.le (by omega) b2
    · obtain ⟨o, o1, o2, o3⟩ := mix _ _ _ b1 b2 b3 b4 a
      exact ⟨-o, trivial, by linear_combination -o1, .inr ⟨by rwa [abs_neg], by rwa [abs_sub_comm]⟩⟩
  · obtain ⟨b1, b2, b3⟩ := slot_at0 hc h0 R hS hz b
    rw [← sideLen_eq hz]
    rcases act _ a with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4⟩
    · exact reg a1 b1 (by omega) a2 b2 b3.le
    · obtain ⟨o, o1, o2, o3⟩ := mix _ _ _ a1 a2 a3 a4 b
      exact ⟨o, trivial, o1, .inr ⟨o2, o3⟩⟩
  · exact ⟨0, trivial, by rw [uniq a b]; ring, .inl rfl⟩

end later

end CriticalFK.P2265
