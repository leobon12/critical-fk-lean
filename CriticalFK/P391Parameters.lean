import CriticalFK.P391Kernel
import CriticalFK.P391Tail

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P391
open S19

lemma linear_le_exp {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    (k + 1 : ℝ) ≤ (1 + 1 / ε) * Real.exp (ε * k) := by
  have he := Real.add_one_le_exp (ε * k)
  have he1 : 1 ≤ Real.exp (ε * k) := Real.one_le_exp (by positivity)
  have hk : (k : ℝ) ≤ Real.exp (ε * k) / ε := by
    apply (le_div_iff₀ hε).mpr
    nlinarith
  calc
    _ ≤ Real.exp (ε * k) / ε + Real.exp (ε * k) := add_le_add hk he1
    _ = _ := by ring

/-- The block length divided by the success probability has arbitrarily small
exponential growth in the band index. -/
lemma tail_parameters {ε : ℝ} (hε : 0 < ε) : ∃ D > 0,
    ∀ P ≥ 1, ∀ k : ℕ, ∃ q : ℝ, ∃ L : ℕ,
      0 < q ∧ q ≤ 1 ∧ 0 < L ∧ (L : ℝ) / q ≤ D * Real.exp (ε * k) ∧
      ∀ p : ℕ, 0 < p → (p : ℝ) ≤ P → ∀ m : ℕ,
        spineLaw (upperTransition K P) p {x | (m : ℝ≥0∞) ≤ spineVisits P k x} ≤
          ENNReal.ofReal ((1 - q) ^ ((m - 1) / L)) := by
  obtain ⟨θ₀, C₀, hθ₀, hC₀, H⟩ := P390.U10_6_visittail_of K kernel_contract
  let θ := min (θ₀ / 2) (ε / (2 * C₀))
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ' : θ < θ₀ := (min_le_left _ _).trans_lt (by linarith)
  have hs : C₀ * θ ≤ ε / 2 := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * C₀)).mp (min_le_right (θ₀ / 2) (ε / (2 * C₀)))
    dsimp [θ]; nlinarith
  obtain ⟨c, C, hc, hC, HH⟩ := H θ ⟨hθ, hθ'⟩
  let E := (C + 1) * (1 + 1 / (ε / 2))
  refine ⟨E / c, by dsimp [E]; positivity, fun P hP k => ?_⟩
  obtain ⟨q, hq, hq1, hqlo, ht⟩ := HH P hP k
  let L := max 1 ⌈C * (k + 1 : ℝ)⌉₊
  have hL : 0 < L := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hLu : (L : ℝ) ≤ E * Real.exp (ε / 2 * k) := by
    have hceil := (Nat.ceil_lt_add_one (show 0 ≤ C * (k + 1 : ℝ) by positivity)).le
    have hl : (L : ℝ) ≤ (C + 1) * (k + 1 : ℝ) := by
      rw [Nat.cast_max, Nat.cast_one]
      apply max_le
      · nlinarith [show (0 : ℝ) ≤ k by positivity]
      · nlinarith [show (0 : ℝ) ≤ k by positivity]
    exact hl.trans (by dsimp [E]; nlinarith [linear_le_exp (half_pos hε) k])
  have hlow : c * Real.exp (-(ε / 2) * k) ≤ q := by
    apply le_trans _ hqlo
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply Real.exp_le_exp.mpr
    nlinarith [show (0 : ℝ) ≤ k by positivity]
  refine ⟨q, L, hq, hq1, hL, ?_, ht⟩
  calc
    (L : ℝ) / q ≤ (E * Real.exp (ε / 2 * k)) / (c * Real.exp (-(ε / 2) * k)) :=
      div_le_div₀ (by positivity) hLu (by positivity) hlow
    _ = E / c * Real.exp (ε * k) := by
      rw [mul_div_mul_comm, ← Real.exp_sub]
      congr 2
      ring

end CriticalFK.P391
