import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith

/-! Deterministic mass inequalities for a labelled partition. No law for
the signs is needed. A bounded energy budget then forces the squared
generation masses to be summable. -/

noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped BigOperators

namespace CriticalFK.P38

theorem sum_sq_le_signed_mass {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    2 * ∑ i ∈ s, x i ^ 2 ≤ (∑ i ∈ s, x i) ^ 2 + (∑ i ∈ s, |x i|) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hb := Finset.abs_sum_le_sum_abs x s
    have hp : 0 ≤ (∑ j ∈ s, x j) * x i + (∑ j ∈ s, |x j|) * |x i| := by
      have h1 := neg_abs_le ((∑ j ∈ s, x j) * x i)
      rw [abs_mul] at h1
      have h2 := mul_le_mul_of_nonneg_right hb (abs_nonneg (x i))
      linarith
    nlinarith [sq_abs (x i)]

theorem tsum_sq_le_signed_mass {ι : Type*} (x : ι → ℝ)
    (hs : Summable x) (ha : Summable (fun i => |x i|))
    (hq : Summable (fun i => x i ^ 2)) :
    2 * ∑' i, x i ^ 2 ≤ (∑' i, x i) ^ 2 + (∑' i, |x i|) ^ 2 := by
  exact le_of_tendsto_of_tendsto
    (tendsto_const_nhds.mul hq.hasSum)
    ((hs.hasSum.pow 2).add (ha.hasSum.pow 2))
    (Filter.Eventually.of_forall fun s => sum_sq_le_signed_mass s x)

theorem summable_sq_of_nonneg {ι : Type*} {m : ι → ℝ}
    (hm : ∀ i, 0 ≤ m i) (hs : Summable m) : Summable (fun i => m i ^ 2) := by
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg (m i)) (fun i => ?_)
    (hs.mul_left (∑' i, m i))
  have h := hs.le_tsum i (fun j _ => hm j)
  nlinarith [mul_le_mul_of_nonneg_right h (hm i)]

/-- Arbitrary signs, with a fixed absolute label, give the needed lower
bound on the square of their total weighted mass. -/
theorem signed_partition_mass_bound {ι : Type*} {m x : ι → ℝ} {a : ℝ}
    (_ha : 0 < a) (hm : ∀ i, 0 ≤ m i) (hs : Summable m)
    (hx : ∀ i, |x i| = a * m i) :
    2 * a ^ 2 * (∑' i, m i ^ 2) ≤ (∑' i, x i) ^ 2 + a ^ 2 * (∑' i, m i) ^ 2 := by
  have habs : Summable (fun i => |x i|) := by
    simp only [hx]
    exact hs.mul_left a
  have hsum : Summable x := habs.of_abs
  have he (i : ι) : x i ^ 2 = a ^ 2 * m i ^ 2 := by
    rw [← sq_abs, hx, mul_pow]
  have hsq : Summable (fun i => x i ^ 2) := by
    simp only [he]
    exact (summable_sq_of_nonneg hm hs).mul_left _
  have hb := tsum_sq_le_signed_mass x hsum habs hsq
  simp only [he, hx, tsum_mul_left, mul_pow] at hb
  nlinarith [hb]

/-- The telescoping estimate keeps the terminal mass term. -/
theorem mass_energy_sum_bound {s v : ℕ → ℝ} {a : ℝ}
    (h : ∀ n, a * (2 * s (n + 1) - s n) ≤ v (n + 1) - v n) (n : ℕ) :
    a * ((∑ k ∈ Finset.range n, s (k + 1)) + s n - s 0) ≤ v n - v 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn := h n
    nlinarith

/-- A bounded variance budget makes the squared masses summable. -/
theorem summable_mass_of_energy {s v : ℕ → ℝ} {a B : ℝ}
    (ha : 0 < a) (hs : ∀ n, 0 ≤ s n) (hv : ∀ n, v n ≤ B)
    (h : ∀ n, a * (2 * s (n + 1) - s n) ≤ v (n + 1) - v n) :
    Summable (fun n => s (n + 1)) := by
  apply summable_of_sum_range_le (fun n => hs (n + 1))
    (c := s 0 + (B - v 0) / a)
  intro n
  have h1 := mass_energy_sum_bound h n
  have h2 := mul_nonneg ha.le (hs n)
  have h3 := hv n
  have h4 : a * ((∑ k ∈ Finset.range n, s (k + 1)) - s 0) ≤ B - v 0 := by
    nlinarith
  have h5 := (le_div_iff₀ ha).2 (by nlinarith [h4] :
    ((∑ k ∈ Finset.range n, s (k + 1)) - s 0) * a ≤ B - v 0)
  linarith

theorem tendsto_mass_zero_of_energy {s v : ℕ → ℝ} {a B : ℝ}
    (ha : 0 < a) (hs : ∀ n, 0 ≤ s n) (hv : ∀ n, v n ≤ B)
    (h : ∀ n, a * (2 * s (n + 1) - s n) ≤ v (n + 1) - v n) :
    Tendsto (fun n => s (n + 1)) atTop (𝓝 0) :=
  (summable_mass_of_energy ha hs hv h).tendsto_atTop_zero

#print axioms tsum_sq_le_signed_mass
#print axioms summable_mass_of_energy

end CriticalFK.P38
