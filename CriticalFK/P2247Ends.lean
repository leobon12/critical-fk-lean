import CriticalFK.P2247Arc

/-! P2247, the ends of the slices of a ring as numbers, for a ring which runs forwards or backwards. -/
noncomputable section
namespace CriticalFK.P2247
section num
variable {N L : ℕ} {r : ℕ → ℕ}

/-- The ends of a slice in the order of the loop. -/
def lowEnd (rev : Bool) (N : ℕ) (r : ℕ → ℕ) (lo hi : ℕ) : ℕ := if rev then N - r hi else r lo
def highEnd (rev : Bool) (N : ℕ) (r : ℕ → ℕ) (lo hi : ℕ) : ℕ := if rev then N - r lo else r hi
theorem low_f {N r lo hi} : lowEnd false N r lo hi = r lo := rfl
theorem low_t {N r lo hi} : lowEnd true N r lo hi = N - r hi := rfl
theorem high_f {N r lo hi} : highEnd false N r lo hi = r hi := rfl
theorem high_t {N r lo hi} : highEnd true N r lo hi = N - r lo := rfl

theorem r_inj (hm : ∀ x y, x < y → y ≤ L → r x < r y) {x y} (hx : x ≤ L) (hy : y ≤ L) : r x = r y ↔ x = y := by
  refine ⟨fun h => ?_, congrArg r⟩
  rcases lt_trichotomy x y with h' | h' | h'
  · exact absurd h (hm x y h' hy).ne
  · exact h'
  · exact absurd h (hm y x h' hx).ne'
theorem r_le (hm : ∀ x y, x < y → y ≤ L → r x < r y) {x y} (h : x ≤ y) (hy : y ≤ L) : r x ≤ r y := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (hm x y h hy).le

theorem ends_lt (h1 : ∀ x, r x ≤ N) (hm : ∀ x y, x < y → y ≤ L → r x < r y) (rev : Bool) {lo hi} (h : lo < hi) (h' : hi ≤ L) :
    lowEnd rev N r lo hi < highEnd rev N r lo hi ∧ highEnd rev N r lo hi ≤ N := by
  have a := hm lo hi h h'
  have b := h1 hi
  clear h1 hm
  cases rev
  · rw [low_f, high_f]; exact ⟨a, b⟩
  · rw [low_t, high_t]; omega

theorem ends_apart (h1 : ∀ x, r x ≤ N) (hm : ∀ x y, x < y → y ≤ L → r x < r y) (rev : Bool) {lo hi lo' hi'} (h : lo < hi) (h' : hi ≤ L) (g : lo' < hi') (g' : hi' ≤ L) (ha : hi ≤ lo' ∨ hi' ≤ lo) :
    highEnd rev N r lo hi ≤ lowEnd rev N r lo' hi' ∨ highEnd rev N r lo' hi' ≤ lowEnd rev N r lo hi := by
  have b : r hi ≤ r lo' ∨ r hi' ≤ r lo := ha.imp (fun a => r_le hm a (g.le.trans g')) fun a => r_le hm a (h.le.trans h')
  clear h1 hm
  cases rev
  · rw [low_f, high_f, low_f, high_f]; exact b
  · rw [low_t, high_t, low_t, high_t]; exact b.symm.imp (fun a => Nat.sub_le_sub_left a _) fun a => Nat.sub_le_sub_left a _

theorem ends_next (h1 : ∀ x, r x ≤ N) (h0 : r 0 = 0) (hN : r L = N) (hm : ∀ x y, x < y → y ≤ L → r x < r y) (rev : Bool) {lo hi lo' hi'} (h : lo < hi) (h' : hi ≤ L) (g : lo' < hi') (g' : hi' ≤ L) :
    (lowEnd rev N r lo' hi' = highEnd rev N r lo hi ∨ (highEnd rev N r lo hi = N ∧ lowEnd rev N r lo' hi' = 0)) ↔
      if rev then hi' = lo ∨ (hi' = L ∧ lo = 0) else hi = lo' ∨ (hi = L ∧ lo' = 0) := by
  have l1 : lo ≤ L := h.le.trans h'
  have l2 : lo' ≤ L := g.le.trans g'
  have z (x) (hx : x ≤ L) : r x = 0 ↔ x = 0 := by have := r_inj hm hx (Nat.zero_le L); rwa [h0] at this
  have t (x) (hx : x ≤ L) : r x = N ↔ x = L := by have := r_inj hm hx le_rfl; rwa [hN] at this
  cases rev with
  | false =>
    rw [low_f, high_f, ite_eq_right (by simp), z _ l2, t _ h', eq_comm, r_inj hm h' l2]
  | true =>
    rw [low_t, high_t, ite_eq_left rfl, ← r_inj hm g' l1, ← t _ g', ← z _ l1]
    have b1 := h1 lo
    have b2 := h1 hi'
    have b3 : r lo < N := (hm lo hi h h').trans_le (h1 hi)
    clear h1 hm z t
    omega
end num
end CriticalFK.P2247
