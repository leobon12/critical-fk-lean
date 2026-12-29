import CriticalFK.F11Growth
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace CriticalFK.F11

open Filter
open scoped Topology

/-- Explicit exponents approaching the critical exponent from below. -/
noncomputable def recordExponent (ξ : ℝ) (n : ℕ) : ℝ := ξ - ξ / ((n : ℝ) + 2)

theorem recordExponent_pos {ξ : ℝ} (hξ : 0 < ξ) (n : ℕ) :
    0 < recordExponent ξ n := by
  have hn : (1 : ℝ) < (n : ℝ) + 2 := by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have hd : ξ / ((n : ℝ) + 2) < ξ := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  exact sub_pos.mpr hd

theorem recordExponent_lt {ξ : ℝ} (hξ : 0 < ξ) (n : ℕ) :
    recordExponent ξ n < ξ := by
  have : 0 < ξ / ((n : ℝ) + 2) := by positivity
  exact sub_lt_self _ this

theorem recordExponent_tendsto (ξ : ℝ) :
    Tendsto (recordExponent ξ) atTop (𝓝 ξ) := by
  change Tendsto (fun n : ℕ => ξ - ξ / ((n : ℝ) + 2)) atTop (𝓝 ξ)
  have hd : Tendsto (fun n : ℕ => ξ / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_add_atTop_iff_nat 2).2 (tendsto_const_div_atTop_nhds_zero_nat ξ)
  simpa only [sub_zero] using tendsto_const_nhds.sub hd

/-- A stronger record selection than just the limsup conclusion: the index
at stage n is a running maximum for the explicit exponent above. -/
theorem diagonal_records (A : ℕ → ℝ) {ξ : ℝ} (hξ : 0 < ξ)
    (hA : ∀ j, 0 < A j) (hg : LowerGrowth A ξ) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ n, IsScaleRecord A (recordExponent ξ n) (r n) := by
  apply extraction_forall_of_frequently
  intro n
  rw [frequently_atTop]
  exact arbitrarily_late_records A hA hg (recordExponent_pos hξ n) (recordExponent_lt hξ n)

theorem record_scales (A : ℕ → ℝ) {ξ : ℝ} (hξ : 0 < ξ)
    (hA : ∀ j, 0 < A j) (hg : LowerGrowth A ξ) :
    ∃ r : ℕ → ℕ, StrictMono r ∧
      (∀ i : ℕ, ∀ ε > 0, ∀ᶠ n in atTop,
        A (r n - i) / A (r n) ≤ shellWeight ξ i + ε) ∧
      (∀ i : ℕ, Filter.limsup (fun n => A (r n - i) / A (r n)) atTop ≤
        shellWeight ξ i) := by
  obtain ⟨r, hr, hrec⟩ := diagonal_records A hξ hA hg
  have hb (i : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, A (r n - i) / A (r n) ≤ shellWeight ξ i + ε := by
    have ht : Tendsto (fun n => (2 : ℝ) ^ (-recordExponent ξ n * (i : ℝ)))
        atTop (𝓝 (shellWeight ξ i)) :=
      (Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp
        ((recordExponent_tendsto ξ).neg.mul_const (i : ℝ))
    filter_upwards [hr.tendsto_atTop (eventually_ge_atTop i),
      ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with n hn hne
    exact (record_ratio A hA hn (hrec n)).trans hne.le
  refine ⟨r, hr, hb, ?_⟩
  intro i
  have hc : IsCoboundedUnder (· ≤ ·) atTop (fun n => A (r n - i) / A (r n)) :=
    isCoboundedUnder_le_of_le atTop (fun n => div_nonneg (hA _).le (hA _).le)
  apply le_of_forall_pos_le_add
  intro ε hε
  exact limsup_le_of_le hc (hb i ε hε)

#print axioms diagonal_records
#print axioms record_scales

end CriticalFK.F11
