import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace CriticalFK.F14
open Filter
open scoped Topology

/-- A bounded array of nonnegative masses whose fixed atoms vanish annihilates
any bounded sequence tending to zero. -/
lemma vanishing_weighted_average (w : ℕ → ℕ → ℝ) (e : ℕ → ℝ)
    (hw : ∀ n k, 0 ≤ w n k) (he : ∀ k, 0 ≤ e k)
    (hs : ∀ n, Summable (w n))
    {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hmass : ∀ᶠ n in atTop, ∑' k, w n k ≤ B)
    (hbound : ∀ k, e k ≤ M)
    (hatom : ∀ k, Tendsto (fun n => w n k) atTop (𝓝 0))
    (hlim : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => ∑' k, w n k * e k) atTop (𝓝 0) := by
  have hprod (n : ℕ) : Summable (fun k => w n k * e k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (hw n k) (he k))
      (fun k => mul_le_mul_of_nonneg_left (hbound k) (hw n k)) ((hs n).mul_right M)
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (tsum_nonneg fun k => mul_nonneg (hw n k) (he k))
  · intro ε hε
    let δ := ε / (2 * (B + 1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hδ))
    have hhead : Tendsto (fun n => ∑ k ∈ Finset.range K, w n k * e k) atTop (𝓝 0) := by
      simpa only [zero_mul, Finset.sum_const_zero] using
        tendsto_finsetSum (Finset.range K) (fun k _ => (hatom k).mul_const (e k))
    filter_upwards [hmass, hhead.eventually (Iio_mem_nhds (half_pos hε))] with n hn hh
    have htail : (∑' k, w n (k + K) * e (k + K)) ≤ δ * B := by
      calc
        _ ≤ ∑' k, w n (k + K) * δ := by
          apply Summable.tsum_le_tsum _ ((hprod n).comp_injective (add_left_injective K))
            (((hs n).comp_injective (add_left_injective K)).mul_right δ)
          intro k
          exact mul_le_mul_of_nonneg_left (hK (k + K) (by omega)).le (hw n _)
        _ = δ * ∑' k, w n (k + K) := by rw [tsum_mul_right, mul_comm]
        _ ≤ δ * B := by
          apply mul_le_mul_of_nonneg_left _ hδ.le
          calc
            _ ≤ ∑' k, w n k := by
              rw [← (hs n).sum_add_tsum_nat_add K]
              exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => hw n k)
            _ ≤ B := hn
    rw [← (hprod n).sum_add_tsum_nat_add K]
    have hδB : δ * B ≤ ε / 2 := by
      dsimp [δ]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity : 0 < 2 * (B + 1))).2
      nlinarith
    linarith

end CriticalFK.F14
