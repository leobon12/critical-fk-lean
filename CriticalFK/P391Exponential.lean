import CriticalFK.P391Parameters
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P391
open S19

lemma floor_div_lower {T : ℝ} {L : ℕ} (hL : 0 < L) :
    T ≤ ((⌊T⌋₊ / L : ℕ) + 1 : ℝ) * L := by
  have hn : ⌊T⌋₊ + 1 ≤ (⌊T⌋₊ / L + 1) * L := by
    have := Nat.div_add_mod ⌊T⌋₊ L
    have := Nat.mod_lt ⌊T⌋₊ hL
    nlinarith
  exact (Nat.lt_floor_add_one T).le.trans (by exact_mod_cast hn)

lemma geometric_floor_bound {q T : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    {L : ℕ} (hL : 0 < L) :
    (1 - q) ^ (⌊T⌋₊ / L) ≤ Real.exp (1 - T * q / L) := by
  have he : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
  have hf := mul_le_mul_of_nonneg_right (floor_div_lower (T := T) hL) hq.le
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hnum : -q * (⌊T⌋₊ / L : ℕ) ≤ 1 - T * q / L := by
    have hh : T * q / L ≤ ((⌊T⌋₊ / L : ℕ) + 1 : ℝ) * q := by
      apply (div_le_iff₀ hL0).mpr
      nlinarith [hf]
    nlinarith
  calc
    _ ≤ (Real.exp (-q)) ^ (⌊T⌋₊ / L) := pow_le_pow_left₀ (by linarith) he _
    _ = Real.exp (-q * (⌊T⌋₊ / L : ℕ)) := by rw [mul_comm, Real.exp_nat_mul]
    _ ≤ _ := Real.exp_le_exp.mpr hnum

/-- The safe shifted geometric tail still gives a uniform exponential tail
at the integer just above a real threshold. -/
lemma scaled_tail_bound {ε D A : ℝ} (hD : 0 < D) (hA : 0 ≤ A)
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) {L k : ℕ} (hL : 0 < L)
    (hr : (L : ℝ) / q ≤ D * Real.exp (ε * k)) :
    (1 - q) ^ (⌊A * Real.exp (2 * ε * k)⌋₊ / L) ≤
      Real.exp (1 - (A / D) * Real.exp (ε * k)) := by
  apply (geometric_floor_bound hq hq1 hL).trans
  apply Real.exp_le_exp.mpr
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hratio : 1 / (D * Real.exp (ε * k)) ≤ q / L := by
    apply (div_le_div_iff₀ (by positivity) hL0).mpr
    have := (div_le_iff₀ hq).mp hr
    nlinarith
  have hh := mul_le_mul_of_nonneg_left hratio
    (show 0 ≤ A * Real.exp (2 * ε * k) by positivity)
  have heq : A * Real.exp (2 * ε * k) * (1 / (D * Real.exp (ε * k))) =
      A / D * Real.exp (ε * k) := by
    have he : Real.exp (2 * ε * k) = Real.exp (ε * k) * Real.exp (ε * k) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he]
    field_simp
  rw [heq] at hh
  exact sub_le_sub_left (by simpa only [mul_div_assoc] using hh) 1

lemma exponential_sum_small {D ε η : ℝ} (hD : 0 < D) (hε : 0 < ε) (hη : 0 < η) :
    ∃ τ > 0, (∀ k : ℕ,
      D * Real.exp (3 * k) * Real.exp (1 - τ * Real.exp (ε * k)) ≤
        D * Real.exp (1 - τ) * Real.exp (-1) ^ k) ∧
      (∑' k : ℕ, ENNReal.ofReal (D * Real.exp (1 - τ) * Real.exp (-1) ^ k)) ≤
        ENNReal.ofReal η := by
  have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hd : 0 < 1 - Real.exp (-1) := sub_pos.mpr he
  let τ := max 1 (max (4 / ε) (1 + Real.log (D / (η * (1 - Real.exp (-1))))))
  have hτ : 0 < τ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htε : 4 ≤ τ * ε := by
    apply (div_le_iff₀ hε).mp
    exact (le_max_left _ _).trans (le_max_right _ _)
  have htlog : 1 + Real.log (D / (η * (1 - Real.exp (-1)))) ≤ τ :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨τ, hτ, ?_, ?_⟩
  · intro k
    rw [mul_assoc D, ← Real.exp_add, ← Real.exp_nat_mul,
      mul_assoc D, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hD.le
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (ε * k)) hτ.le
    have hk : (0 : ℝ) ≤ k := by positivity
    nlinarith [mul_le_mul_of_nonneg_right htε hk]
  · have hcoef : D * Real.exp (1 - τ) ≤ η * (1 - Real.exp (-1)) := by
      have hr : 0 < D / (η * (1 - Real.exp (-1))) := by positivity
      have hex := Real.exp_le_exp.mpr (show 1 - τ ≤ -Real.log (D / (η * (1 - Real.exp (-1)))) by linarith)
      rw [Real.exp_neg, Real.exp_log hr] at hex
      calc
        _ ≤ D * (D / (η * (1 - Real.exp (-1))))⁻¹ :=
          mul_le_mul_of_nonneg_left hex hD.le
        _ = _ := by field_simp
    simp only [ENNReal.ofReal_mul (mul_pos hD (Real.exp_pos _)).le,
      ENNReal.ofReal_pow (Real.exp_pos _).le, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
    change ENNReal.ofReal (D * Real.exp (1 - τ)) / ENNReal.ofReal (1 - Real.exp (-1)) ≤ _
    rw [← ENNReal.ofReal_div_of_pos hd]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hd).mpr hcoef)

end CriticalFK.P391
