import CriticalFK.P72Marks
import CriticalFK.S03DefsAnalytic

/-! The core coefficients by inclusion and exclusion over nonroot leaves. -/
noncomputable section
open scoped Classical
open Finset
namespace CriticalFK.P72
open ST1 S03

theorem isCore_iff {n : ℕ+} (x : Decorated n) : IsCore x ↔ leaves x.1.val = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine forall_congr' fun a => ?_
  rw [mem_leaves, not_and]
  have : a.1 ≠ 0 ↔ a.1 ≠ (root n).1 := by
    have h0 : (0 : Fin (n : ℕ)) = (root n).1 := by
      apply Fin.ext; simp [root]
    rw [h0]
  exact imp_congr this Iff.rfl

theorem alternating (L N : ℕ) (h : L < N) :
    ∑ j ∈ range N, (-1 : ℚ)^j * (L.choose j : ℚ) = if L = 0 then 1 else 0 := by
  have h1 : ∑ j ∈ range (L+1), (-1 : ℚ)^j * (L.choose j : ℚ) = if L = 0 then 1 else 0 := by
    have := Int.alternating_sum_range_choose (n := L)
    have h2 := congrArg (fun z : ℤ => (z : ℚ)) this
    push_cast at h2; exact h2
  rw [← h1]
  symm
  refine Finset.sum_subset (Finset.range_mono h) fun j _ hj => ?_
  rw [Nat.choose_eq_zero_of_lt (by simpa using hj)]; simp

theorem leaves_card_lt {n : ℕ+} (σ : Rotation n) : (leaves σ).card < 2 * (n : ℕ) := by
  have h : leaves σ ⊂ Finset.univ := by
    refine Finset.ssubset_univ_iff.2 fun h => ?_
    have := h ▸ Finset.mem_univ (root n)
    exact ((mem_leaves _ _).1 this).1 rfl
  have := Finset.card_lt_card h
  simpa [Dart, mul_comm] using this

theorem sum_class {n : ℕ+} (f : Decorated n → ℚ) (hf : ∀ p x, f (act p x) = f x) :
    ∑ M : ST1.F n, f (representative M) = (∑ x, f x) / Fintype.card (G n) := by
  have h1 : (Fintype.card (G n) : ℚ) ≠ 0 := by exact_mod_cast (card_G_pos n).ne'
  rw [sum_labelled f hf, mul_div_cancel_left₀ _ h1]

theorem Z_eq (n : ℕ+) : S03.Z n = ((u n 0 : ℚ) : ℝ) := by
  have h := sum_class (n := n) wt wt_act
  have h2 : u n 0 = (ST1.FiniteModel.partitionFunction n : ℚ) := by
    unfold u U; simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
    rw [← h, ST1.FiniteModel.partitionFunction, Nat.cast_sum]; rfl
  rw [h2, S03.Z, dite_eq_left n.pos]; norm_cast

def coreSum (n : ℕ+) : ℝ := ∑ M : ST1.F n,
    if IsCore (representative M) then (ST1.FiniteModel.classWeight M : ℝ) else 0

theorem coreCoefficient_pnat (n : ℕ+) : coreCoefficient n = coreSum n := by
  have key : ∀ m : ℕ+, m = n → coreSum m = coreSum n := fun m h => by rw [h]
  rw [← key ⟨n, n.pos⟩ rfl]
  simp only [coreCoefficient, coreSum, n.pos, dite_true]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext M; simp only [Finset.mem_univ]

theorem core_eq (n : ℕ+) :
    coreCoefficient n = ((∑ j ∈ range (n : ℕ), (-1 : ℚ)^j * u n j : ℚ) : ℝ) := by
  have h := sum_class (n := n) (fun x => if IsCore x then wt x else 0) (by
    intro p x
    simp only [isCore_iff, wt_act, leaves_act, Finset.map_eq_empty])
  have h2 : ∑ x : Decorated n, (if IsCore x then wt x else 0) =
      ∑ j ∈ range (2 * (n : ℕ)), (-1 : ℚ)^j * U n j := by
    unfold U
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h3 := alternating _ _ (leaves_card_lt x.1.val)
    calc (if IsCore x then wt x else 0) = wt x * (if (leaves x.1.val).card = 0 then 1 else 0) := by
          simp only [isCore_iff, Finset.card_eq_zero]; split <;> simp
      _ = _ := by
          rw [← h3, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have h4 : ∑ M : ST1.F n, (if IsCore (representative M) then wt (representative M) else 0) =
      ∑ j ∈ range (n : ℕ), (-1 : ℚ)^j * u n j := by
    rw [h, h2, Finset.sum_div]
    symm
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_).trans
      (Finset.sum_congr rfl fun j _ => ?_)
    · rw [u_large n j (by simpa using hj), mul_zero]
    · rw [u, mul_div_assoc]
  rw [← h4, coreCoefficient_pnat, coreSum, Rat.cast_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  split
  · rfl
  · simp

/-- Signed number of ways to add depth-one leaves of weight three. -/
def bcoef (n j : ℕ) : ℝ := (-3)^j * ((2*n+j-1).choose j : ℝ)

theorem coreCoefficient_eq (m : ℕ) :
    coreCoefficient m = ∑ p ∈ antidiagonal m, S03.Z p.1 * bcoef p.1 p.2 := by
  by_cases hm : 0 < m
  · have h := core_eq ⟨m, hm⟩
    change coreCoefficient m = _ at h
    have hz : S03.Z 0 = 0 := by simp [S03.Z]
    rw [h, ← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Rat.cast_sum]
    simp only [Prod.swap, Nat.sub_self, hz, zero_mul]
    rw [add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < m := Finset.mem_range.1 hj
    let n : ℕ+ := ⟨m - j, by omega⟩
    have h1 := u_closed n j ⟨m, hm⟩ (by change m = m - j + j; omega)
    have h2 := Z_eq n
    change S03.Z (m - j) = _ at h2
    rw [h2, h1, bcoef]
    change (((-1)^j * (3^j * ((2*(m-j)+j-1).choose j : ℚ) * u n 0) : ℚ) : ℝ) = _
    push_cast
    rw [show (-3 : ℝ) = -1 * 3 by norm_num, mul_pow]; ring
  · obtain rfl : m = 0 := by omega
    simp [coreCoefficient, S03.Z]

theorem Z_nonneg (n : ℕ) : 0 ≤ S03.Z n := by unfold S03.Z; split <;> positivity
theorem coreCoefficient_nonneg (n : ℕ) : 0 ≤ coreCoefficient n := by
  unfold coreCoefficient; split
  · exact Finset.sum_nonneg fun M _ => by split <;> positivity
  · exact le_rfl
end CriticalFK.P72
