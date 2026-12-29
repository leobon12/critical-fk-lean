import CriticalFK.F11Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CriticalFK.F11

open Filter
open scoped Topology

/-- A slightly larger growth exponent makes the normalized sequence diverge. -/
theorem normalized_growth_tendsto (A : ℕ → ℝ) {ξ σ : ℝ}
    (hg : LowerGrowth A ξ) (hσ : 0 < σ) (hσξ : σ < ξ) :
    Tendsto (fun j => A j / (2 : ℝ) ^ (σ * (j : ℝ))) atTop atTop := by
  obtain ⟨τ, hστ, hτξ⟩ := exists_between hσξ
  obtain ⟨c, hc, J, hJ⟩ := hg τ (hσ.trans hστ) hτξ
  have ht : Tendsto (fun j : ℕ => c * (2 : ℝ) ^ ((τ - σ) * (j : ℝ)))
      atTop atTop :=
    Tendsto.const_mul_atTop hc ((tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
      (Tendsto.const_mul_atTop (sub_pos.mpr hστ) tendsto_natCast_atTop_atTop))
  apply tendsto_atTop_mono' atTop _ ht
  filter_upwards [eventually_ge_atTop J] with j hj
  calc
    c * (2 : ℝ) ^ ((τ - σ) * (j : ℝ)) =
        (c * (2 : ℝ) ^ (τ * (j : ℝ))) / (2 : ℝ) ^ (σ * (j : ℝ)) := by
      rw [sub_mul, Real.rpow_sub (by norm_num)]
      ring
    _ ≤ A j / (2 : ℝ) ^ (σ * (j : ℝ)) :=
      div_le_div_of_nonneg_right (hJ j hj) (Real.rpow_pos_of_pos (by norm_num) _).le

/-- An unbounded real sequence has arbitrarily late running maxima. -/
theorem late_running_maxima (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) (N : ℕ) :
    ∃ j ≥ N, ∀ i ≤ j, f i ≤ f j := by
  obtain ⟨b, hb, hmax⟩ := (Finset.range (N + 1)).exists_max_image f (by simp)
  obtain ⟨m, hm⟩ := (hf.eventually_gt_atTop (f b)).exists
  obtain ⟨j, hj, hrec⟩ := (Finset.range (m + 1)).exists_max_image f (by simp)
  have hmj : f m ≤ f j := hrec m (Finset.mem_range.mpr (Nat.lt_succ_self _))
  refine ⟨j, ?_, ?_⟩
  · by_contra hn
    have hjN : j < N + 1 := by omega
    have := hmax j (Finset.mem_range.mpr hjN)
    linarith
  · intro i hi
    apply hrec i
    have hjm := Finset.mem_range.mp hj
    exact Finset.mem_range.mpr (by omega)

theorem arbitrarily_late_records (A : ℕ → ℝ) {ξ σ : ℝ}
    (hA : ∀ j, 0 < A j) (hg : LowerGrowth A ξ) (hσ : 0 < σ) (hσξ : σ < ξ) :
    ∀ N, ∃ j ≥ N, IsScaleRecord A σ j := by
  exact late_running_maxima _ (normalized_growth_tendsto A hg hσ hσξ)

/-- A finite-index record gives the exact backward-offset bound. -/
theorem record_ratio (A : ℕ → ℝ) {σ : ℝ} (hA : ∀ j, 0 < A j)
    {j i : ℕ} (hi : i ≤ j) (hr : IsScaleRecord A σ j) :
    A (j - i) / A j ≤ (2 : ℝ) ^ (-σ * (i : ℝ)) := by
  have hh := hr (j - i) (Nat.sub_le _ _)
  have hpow (x : ℝ) : 0 < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) _
  have hc := (div_le_div_iff₀ (hpow (σ * ((j - i : ℕ) : ℝ)))
    (hpow (σ * (j : ℝ)))).mp hh
  calc
    A (j - i) / A j ≤ (2 : ℝ) ^ (σ * ((j - i : ℕ) : ℝ)) /
        (2 : ℝ) ^ (σ * (j : ℝ)) := by
      apply (div_le_div_iff₀ (hA j) (hpow (σ * (j : ℝ)))).mpr
      simpa only [mul_comm] using hc
    _ = (2 : ℝ) ^ (-σ * (i : ℝ)) := by
      rw [← Real.rpow_sub (by norm_num), Nat.cast_sub hi]
      congr 1
      ring

#print axioms normalized_growth_tendsto
#print axioms arbitrarily_late_records
#print axioms record_ratio

end CriticalFK.F11
