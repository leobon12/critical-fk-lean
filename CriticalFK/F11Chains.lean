import CriticalFK.F11Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CriticalFK.F11

open Filter
open scoped Topology BigOperators

theorem upper_chain_bound {ι : Type*} (s : Finset ι) (w charge : ι → ℝ)
    {a K L cost error : ℝ} (ha : 0 < a) (hK : 0 ≤ K)
    (hcharge : ∀ i ∈ s, a * w i ≤ charge i)
    (hbudget : ∑ i ∈ s, charge i ≤ L)
    (hcost : cost ≤ K * (∑ i ∈ s, w i) + error) :
    cost ≤ (K / a) * L + error := by
  have hs : a * (∑ i ∈ s, w i) ≤ L := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hcharge).trans hbudget
  have hm := mul_le_mul_of_nonneg_left hs (div_nonneg hK ha.le)
  have he : (K / a) * a = K := div_mul_cancel₀ _ ha.ne'
  rw [← mul_assoc, he] at hm
  linarith

theorem lower_chain_bound {ι : Type*} (s : Finset ι) (w cost : ι → ℝ)
    {b k D budget error : ℝ} (hb : 0 < b) (hk : 0 ≤ k)
    (hcost : ∀ i ∈ s, k * w i ≤ cost i)
    (hbudget : ∑ i ∈ s, cost i ≤ budget)
    (hspan : D ≤ b * (∑ i ∈ s, w i) + error) :
    (k / b) * D ≤ budget + (k / b) * error := by
  have hs : k * (∑ i ∈ s, w i) ≤ budget := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hcost).trans hbudget
  have hm := mul_le_mul_of_nonneg_left hspan (div_nonneg hk hb.le)
  have he : (k / b) * b = k := div_mul_cancel₀ _ hb.ne'
  rw [mul_add, ← mul_assoc, he] at hm
  linarith

theorem upper_chain_limit (witness : ℕ → ℝ → Prop) (error : ℕ → ℝ)
    {bound : ℝ} (he : Tendsto error atTop (𝓝 0))
    (h : ∀ n, ∃ c, witness n c ∧ c ≤ bound + error n) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∃ c, witness n c ∧ c ≤ bound + ε := by
  intro ε hε
  filter_upwards [he.eventually (gt_mem_nhds hε)] with n hn
  obtain ⟨c, hw, hc⟩ := h n
  exact ⟨c, hw, hc.trans (add_le_add le_rfl hn.le)⟩

theorem lower_chain_limit (cost error : ℕ → ℝ) {k b D C : ℝ}
    (he : Tendsto error atTop (𝓝 0)) (hc : Tendsto cost atTop (𝓝 C))
    (h : ∀ᶠ n in atTop, (k / b) * D ≤ cost n + (k / b) * error n) :
    (k / b) * D ≤ C := by
  have ht : Tendsto (fun n => cost n + (k / b) * error n) atTop (𝓝 C) := by
    simpa using hc.add (he.const_mul (k / b))
  exact ge_of_tendsto ht h

theorem lower_chain_liminf (cost error : ℕ → ℝ) {k b D budget : ℝ}
    (he : Tendsto error atTop (𝓝 0))
    (hbudget : ∀ᶠ n in atTop, cost n ≤ budget)
    (h : ∀ᶠ n in atTop, (k / b) * D ≤ cost n + (k / b) * error n) :
    (k / b) * D ≤ Filter.liminf cost atTop := by
  have hc : IsCoboundedUnder (· ≥ ·) atTop cost :=
    (isBoundedUnder_of_eventually_le hbudget).isCoboundedUnder_ge
  have ht : Tendsto (fun n => (k / b) * error n) atTop (𝓝 0) := by
    simpa using he.const_mul (k / b)
  apply le_of_forall_pos_le_add
  intro ε hε
  have hl : (k / b) * D - ε ≤ Filter.liminf cost atTop := by
    apply le_liminf_of_le hc
    filter_upwards [h, ht.eventually (gt_mem_nhds hε)] with n hn hen
    linarith
  linarith

theorem infinite_lower_comparison {D C : ℝ} (hD : 0 < D)
    (h : ∀ k : ℝ, 0 < k → k * D ≤ C) : False := by
  have hp : 0 < (max C 0 + 1) / D := by positivity
  have hh := h _ hp
  rw [div_mul_cancel₀ _ hD.ne'] at hh
  have := le_max_left C 0
  linarith

#print axioms upper_chain_bound
#print axioms lower_chain_bound
#print axioms upper_chain_limit
#print axioms lower_chain_limit
#print axioms lower_chain_liminf
#print axioms infinite_lower_comparison

end CriticalFK.F11
