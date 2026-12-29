import CriticalFK.F11Probability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace CriticalFK.F11

open Filter MeasureTheory
open scoped Topology ENNReal

theorem shellWeight_tendsto {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (shellWeight ξ) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => (2 : ℝ) ^ (-ξ * (n : ℝ))) atTop (𝓝 0)
  exact (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp
    (Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hξ) tendsto_natCast_atTop_atTop)

theorem small_surrounding_circuits {Ω X C : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (K : Set X) (shells : ℕ → Finset ℕ)
    (hole : ℕ → ℕ → Set X) (good : ℕ → ℕ → Set Ω)
    (surrounds : Ω → C → X → Prop) (diameter cost : Ω → C → ℝ)
    (radius : ℕ → ℝ) {ξ B : ℝ} (hξ : 0 < ξ)
    (hradius : Tendsto radius atTop (𝓝 0))
    (hcover : Tendsto (fun n => μ (shellCoverEvent K shells hole good n)ᶜ)
      atTop (𝓝 0))
    (hlocal : ∀ n s, s ∈ shells n → ∀ ω ∈ good n s, ∀ x ∈ K,
      x ∈ hole n s → ∃ c, surrounds ω c x ∧ diameter ω c ≤ radius n ∧
        cost ω c ≤ B * shellWeight ξ n) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ x ∈ K,
      ∃ c, surrounds ω c x ∧ diameter ω c < ε ∧ cost ω c < ε := by
  obtain ⟨r, hr, he⟩ := shell_covers_subsequence μ K shells hole good hcover
  have hw : Tendsto (fun n => B * shellWeight ξ (r n)) atTop (𝓝 0) := by
    simpa using ((shellWeight_tendsto hξ).comp hr.tendsto_atTop).const_mul B
  have hd := hradius.comp hr.tendsto_atTop
  filter_upwards [he] with ω hω
  intro ε hε x hx
  obtain ⟨n, hn, hdn, hwn⟩ :=
    (hω.and ((hd.eventually (gt_mem_nhds hε)).and
      (hw.eventually (gt_mem_nhds hε)))).exists
  obtain ⟨s, hs, hxhole, hgood⟩ := hn x hx
  obtain ⟨c, hc, hdiam, hcost⟩ := hlocal (r n) s hs ω hgood x hx hxhole
  exact ⟨c, hc, hdiam.trans_lt hdn, hcost.trans_lt hwn⟩

#print axioms shellWeight_tendsto
#print axioms small_surrounding_circuits

end CriticalFK.F11
