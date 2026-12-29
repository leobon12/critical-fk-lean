import CriticalFK.S09StatementsBoundary

/-! A macroscopic pinch gives an equal pair in two of finitely many arcs. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P182
open S03 S09

theorem cyclic_lt {p i j : ℕ} (hij : i < j) (hj : j < p) :
    cyclicSeparation p i j = min (j - i) (p - (j - i)) := by
  have h : (j + p - i % p) % p = j - i := by
    rw [Nat.mod_eq_of_lt (hij.trans hj), show j + p - i = j - i + p by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  simp only [cyclicSeparation, h]
theorem cyclic_gt {p i j : ℕ} (hij : j < i) (hi : i < p) :
    cyclicSeparation p i j = min (i - j) (p - (i - j)) := by
  have h : (j + p - i % p) % p = p - (i - j) := by
    rw [Nat.mod_eq_of_lt hi, show j + p - i = p - (i - j) by omega, Nat.mod_eq_of_lt (by omega)]
  simp only [cyclicSeparation, h]
  rw [show p - (p - (i - j)) = i - j by omega, min_comm]

theorem pinch_pair {p : ℕ} {ε : ℝ} (hp : 0 < p) (hε : 0 < ε) {D : Disk p}
    (hD : D ∈ pinchEvent p ε) : ∃ i j, i < j ∧ j < p ∧ boundaryEqual D i j ∧
      ε * p ≤ (j : ℝ) - i ∧ ε * p ≤ (p : ℝ) - ((j : ℝ) - i) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hD' : ε * p ≤ (maximalPinch D : ℝ) := hD
  have h0 : 0 < ε * p := by positivity
  obtain ⟨⟨i, j⟩, hij, he⟩ := Finset.exists_mem_eq_sup ((Finset.range p).product (Finset.range p))
    ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp, Finset.mem_range.mpr hp⟩⟩
    (fun ij => if boundaryEqual D ij.1 ij.2 then cyclicSeparation p ij.1 ij.2 else 0)
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  rw [Finset.mem_range] at hi hj
  change maximalPinch D = _ at he
  rw [he] at hD'
  dsimp only at hD' hi hj
  split_ifs at hD' with heq
  · have key : ∀ i j, i < j → j < p → boundaryEqual D i j →
        ε * p ≤ ((min (j - i) (p - (j - i)) : ℕ) : ℝ) → ∃ i j, i < j ∧ j < p ∧ boundaryEqual D i j ∧
          ε * p ≤ (j : ℝ) - i ∧ ε * p ≤ (p : ℝ) - ((j : ℝ) - i) := by
      intro i j h1 h2 h3 h4
      have h5 : ((min (j - i) (p - (j - i)) : ℕ) : ℝ) ≤ (j - i : ℕ) := by
        exact_mod_cast min_le_left _ _
      have h6 : ((min (j - i) (p - (j - i)) : ℕ) : ℝ) ≤ (p - (j - i) : ℕ) := by
        exact_mod_cast min_le_right _ _
      rw [Nat.cast_sub h1.le] at h5
      rw [Nat.cast_sub (by omega), Nat.cast_sub h1.le] at h6
      exact ⟨i, j, h1, h2, h3, h4.trans h5, h4.trans h6⟩
    rcases lt_trichotomy i j with h | rfl | h
    · rw [cyclic_lt h hj] at hD'; exact key i j h hj heq hD'
    · rw [cyclicSeparation_self p i hp hi] at hD'; push_cast at hD'; linarith
    · rw [cyclic_gt h hi] at hD'
      refine key j i h hi ?_ hD'
      cases D with
      | inl _ => trivial
      | inr _ => exact heq.symm
  · push_cast at hD'; linarith

/-- One of `N` arcs of nearly equal length. -/
def block (p N a : ℕ) : Finset ℕ := (Finset.range p).filter fun i => i * N / p = a

theorem block_close {p N a i i' : ℕ} (hN : 0 < N) (h : i ∈ block p N a) (h' : i' ∈ block p N a) :
    (i : ℝ) - i' ≤ p / N := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
  obtain ⟨-, h2'⟩ := Finset.mem_filter.mp h'
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_range.mp h1)
  have h3 : i * N < p * (a + 1) := by
    have := Nat.lt_mul_div_succ (i * N) hp; rwa [h2] at this
  have h4 : p * a ≤ i' * N := by
    have := Nat.mul_div_le (i' * N) p; rwa [h2'] at this
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h3' : (i : ℝ) * N < p * (a + 1) := by exact_mod_cast h3
  have h4' : (p : ℝ) * a ≤ i' * N := by exact_mod_cast h4
  rw [le_div_iff₀ hN']; nlinarith

theorem block_lt {p N a b i j : ℕ} (hab : a < b) (hi : i ∈ block p N a) (hj : j ∈ block p N b) :
    i < j ∧ j < p := by
  obtain ⟨-, h2⟩ := Finset.mem_filter.mp hi
  obtain ⟨h1', h2'⟩ := Finset.mem_filter.mp hj
  refine ⟨?_, Finset.mem_range.mp h1'⟩
  by_contra h
  have := Nat.div_le_div_right (c := p) (Nat.mul_le_mul_right N (not_lt.mp h))
  omega

theorem mem_block {p N i : ℕ} (hi : i < p) (hN : 0 < N) : i ∈ block p N (i * N / p) ∧ i * N / p < N :=
  ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, rfl⟩,
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm N]; exact Nat.mul_lt_mul_of_pos_right hi hN)⟩
end CriticalFK.P182
