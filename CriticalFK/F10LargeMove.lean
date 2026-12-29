import CriticalFK.F10FiniteMass
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! The large-move alternative in the point-mass/range estimate, proved at
finite lattice level without a local limit theorem. -/
noncomputable section
open scoped ENNReal BigOperators
namespace CriticalFK.F10

@[simp] theorem partialSum_end {n : ℕ} (v : Fin n → ℤ) :
    partialSum v n = ∑ i, v i := by
  simp [partialSum]

/-- Splitting a word at a specified move preserves its product weight. -/
theorem wordWeight_insertNth (q : ℤ → ℝ≥0∞) {n : ℕ}
    (i : Fin (n + 1)) (z : ℤ) (v : Fin n → ℤ) :
    wordWeight q (i.insertNth z v) = q z * wordWeight q v := by
  unfold wordWeight
  rw [Fin.prod_univ_succAbove _ i]
  simp

/-- Conditioning on all the other moves leaves at most one possible value for
the selected move. This is why a point-mass tail, rather than a tail probability,
occurs in the first paragraph of the proof of Lemma 11.8. -/
theorem point_mass_one_large_move (q : ℤ → ℝ≥0∞)
    (hq : (∑' z, q z) = 1) (T : ℝ) (B : ℝ≥0∞)
    (hB : ∀ z : ℤ, T < |(z : ℝ)| → q z ≤ B)
    (n : ℕ) (i : Fin (n + 1)) (y : ℤ) :
    wordMass q (n + 1) (fun v => partialSum v (n + 1) = y ∧ T < |(v i : ℝ)|) ≤ B := by
  classical
  unfold wordMass
  rw [← (Fin.insertNthEquiv (fun _ : Fin (n + 1) => ℤ) i).tsum_eq]
  simp only [Fin.insertNthEquiv, Equiv.coe_fn_mk, partialSum_end, Fin.sum_insertNth,
    Fin.insertNth_apply_same, wordWeight_insertNth]
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  calc
    (∑' v : Fin n → ℤ, ∑' z : ℤ,
        if z + ∑ j, v j = y ∧ T < |(z : ℝ)| then q z * wordWeight q v else 0) ≤
        ∑' v : Fin n → ℤ, B * wordWeight q v := by
      apply ENNReal.tsum_le_tsum
      intro v
      rw [tsum_eq_single (y - ∑ j, v j)]
      · split_ifs with h
        · exact mul_le_mul_left (hB _ h.2) _
        · exact bot_le
      · intro z hz
        apply ite_eq_right
        intro h
        exact hz (by linarith [h.1])
    _ = B := by rw [ENNReal.tsum_mul_left, wordWeight_sum q hq, mul_one]

/-- Finite union bound for word events, without any measurability side condition. -/
theorem wordMass_exists_fin_le {d : ℕ} (q : ℤ → ℝ≥0∞) (n : ℕ)
    (E : Fin d → (Fin n → ℤ) → Prop) :
    wordMass q n (fun v => ∃ i, E i v) ≤ ∑ i, wordMass q n (E i) := by
  classical
  unfold wordMass
  have hswap := ENNReal.tsum_comm (f := fun (i : Fin d) (v : Fin n → ℤ) =>
    if E i v then wordWeight q v else 0)
  simp only [tsum_fintype] at hswap
  rw [hswap]
  apply ENNReal.tsum_le_tsum
  intro v
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    calc
      wordWeight q v = if E i v then wordWeight q v else 0 := (if_pos hi).symm
      _ ≤ ∑ j : Fin d, if E j v then wordWeight q v else 0 :=
        Finset.single_le_sum (f := fun j : Fin d => if E j v then wordWeight q v else 0)
          (fun j _ => bot_le) (Finset.mem_univ i)
  · exact bot_le

/-- Large moves at any time cost at most `n` times their largest lattice mass,
while retaining the specified total displacement. -/
theorem point_mass_large_move (q : ℤ → ℝ≥0∞)
    (hq : (∑' z, q z) = 1) (T : ℝ) (B : ℝ≥0∞)
    (hB : ∀ z : ℤ, T < |(z : ℝ)| → q z ≤ B)
    (n : ℕ) (y : ℤ) :
    wordMass q n (fun v => partialSum v n = y ∧ ∃ i, T < |(v i : ℝ)|) ≤ (n : ℝ≥0∞) * B := by
  classical
  cases n with
  | zero => simp [wordMass]
  | succ n =>
    calc
      _ ≤ wordMass q (n + 1) (fun v => ∃ i,
          partialSum v (n + 1) = y ∧ T < |(v i : ℝ)|) :=
        wordMass_mono _ _ _ _ fun v h => by
          obtain ⟨i, hi⟩ := h.2
          exact ⟨i, h.1, hi⟩
      _ ≤ ∑ i : Fin (n + 1), wordMass q (n + 1)
          (fun v => partialSum v (n + 1) = y ∧ T < |(v i : ℝ)|) :=
        wordMass_exists_fin_le _ _ _
      _ ≤ ∑ _ : Fin (n + 1), B := Finset.sum_le_sum fun i _ =>
        point_mass_one_large_move q hq T B hB n i y
      _ = _ := by simp

#print axioms point_mass_one_large_move
#print axioms point_mass_large_move
end CriticalFK.F10
