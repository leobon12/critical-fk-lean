import CriticalFK.P1694Site

/-! P1694: labels of the entry of a terminal, as a formula in the limit tree, the later children and the two side lengths at the start. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1694
open S08 I01 P1153 P1159 P1163 P560 P1696

/-- Number of the target of the disk at a: the first label which is present. -/
def aim (t : S12.PrimaryInput) (a : S12.Address) : ℕ := if h : ∃ i, Present t a i then Nat.find h else 0

/-- The label j is still on the rim when the children in A are the ones which are still to come. -/
def Keeps (t : S12.PrimaryInput) (a : S12.Address) (A : ℕ → Prop) (j : ℕ) : Prop :=
  Present t a j ∧ ∀ k, Inherits t (P873.child a k) → Present t (P873.child a k) j → A k

/-- The label j lies on the left of the route: the left side jumps when j is cut off. -/
def LeftOf (t : S12.PrimaryInput) (a : S12.Address) (v : S12.PrimaryNode) (j : ℕ) : Prop :=
  ∃ k τ, Inherits t (P873.child a k) ∧ Present t (P873.child a k) j ∧ G (path v) τ ≠ 0 ∧
    P594.perimOf (t (P873.child a k)) = |G (path v) τ| ∧ path v τ 0 ≠ Function.leftLim (fun s => path v s) τ 0

/-- Distance of the label j from the target along the rim, with the sign of the side, in units of the first perimeter. -/
def gap (t : S12.PrimaryInput) (a : S12.Address) (v : S12.PrimaryNode) (j : ℕ) : ℝ :=
  if LeftOf t a v j then - Int.fract (labelAt t a (aim t a) - labelAt t a j) else Int.fract (labelAt t a j - labelAt t a (aim t a))

/-- Position of the label j on the rim of the entry; u are the two sides at its start. -/
def place (t : S12.PrimaryInput) (a : S12.Address) (v : S12.PrimaryNode) (u : E2) (j : ℕ) : ℝ :=
  (u 0 + gap t a v j * tot (path v) 0) / (u 0 + u 1)

theorem aim_spec {t : S12.PrimaryInput} (ht : LabelFine t) (a : S12.Address) : Present t a (aim t a) ∧ (∀ j < aim t a, ¬ Present t a j) ∧
    (∀ k, Inherits t (P873.child a k) → ¬ Present t (P873.child a k) (aim t a)) ∧
    ∀ j, j ≠ aim t a → Present t a j → ∃! k, Inherits t (P873.child a k) ∧ Present t (P873.child a k) j := by
  obtain ⟨i, h1, h2, h3, h4⟩ := ht.target a
  have h : ∃ i, Present t a i := ⟨i, h1⟩
  have e : aim t a = i := by
    unfold aim
    rw [dite_eq_left h]
    exact (Nat.find_eq_iff h).2 ⟨h1, h2⟩
  rw [e]
  simp only [childAddress_eq] at h3 h4
  exact ⟨h1, h2, h3, h4⟩

theorem gap_inj {t : S12.PrimaryInput} (ht : LabelFine t) {a : S12.Address} {v : S12.PrimaryNode} {j l : ℕ} (hj : Present t a j)
    (hl : Present t a l) (h : gap t a v j = gap t a v l) : j = l := by
  obtain ⟨h0, -, h3, -⟩ := aim_spec ht a
  have mem : ∀ {i}, Present t a i → 0 < labelAt t a i ∧ labelAt t a i < 1 := fun h => ⟨ht.pos a _ h, h⟩
  have key : ∀ {i i'}, Present t a i → Present t a i' → ∀ n : ℤ, labelAt t a i - labelAt t a i' = n → i = i' := by
    intro i i' hi hi' n hn
    have h1 := mem hi
    have h2 := mem hi'
    have h5 : (-1 : ℝ) < n := by linarith
    have h6 : (n : ℝ) < 1 := by linarith
    have h5 : -1 < n := by exact_mod_cast h5
    have h6 : n < 1 := by exact_mod_cast h6
    obtain rfl : n = 0 := by omega
    exact ht.inj a i i' hi (by push_cast at hn; linarith)
  have left : ∀ {i}, Present t a i → LeftOf t a v i → 0 < Int.fract (labelAt t a (aim t a) - labelAt t a i) := by
    intro i hi hL
    refine lt_of_le_of_ne (Int.fract_nonneg _) fun h => ?_
    obtain ⟨n, hn⟩ := Int.fract_eq_zero_iff.1 h.symm
    obtain rfl := key h0 hi n hn.symm
    obtain ⟨k, -, h1, h2, -⟩ := hL
    exact h3 k h1 h2
  unfold gap at h
  split_ifs at h with h1 h2 h2
  · obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 (neg_injective h)
    exact (key hl hj n (by linarith)).symm
  · have := left hj h1; have := Int.fract_nonneg (labelAt t a l - labelAt t a (aim t a)); linarith
  · have := left hl h2; have := Int.fract_nonneg (labelAt t a j - labelAt t a (aim t a)); linarith
  · obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 h
    exact key hj hl n (by linarith)

theorem place_inj {t : S12.PrimaryInput} (ht : LabelFine t) {a : S12.Address} {v : S12.PrimaryNode} {u : E2} (h0 : 0 < tot (path v) 0)
    (hu : 0 < u 0 + u 1) {j l : ℕ} (hj : Present t a j) (hl : Present t a l) (h : place t a v u j = place t a v u l) : j = l := by
  unfold place at h
  have h1 := (div_left_inj' hu.ne').1 h
  exact gap_inj ht hj hl (mul_right_cancel₀ h0.ne' (by linarith))

end CriticalFK.P1694
#print axioms CriticalFK.P1694.place_inj
