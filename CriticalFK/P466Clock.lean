import CriticalFK.P466Walk

/-!
# A path read in a clock with pauses
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace CriticalFK.P466

/-- First and last time at which the clock shows `u`. -/
def fst' (c : ℝ≥0 → ℝ≥0) (u : ℝ≥0) : ℝ≥0 := sInf {t | c t = u}
def lst' (c : ℝ≥0 → ℝ≥0) (u : ℝ≥0) : ℝ≥0 := sSup {t | c t = u}

section
variable {c : ℝ≥0 → ℝ≥0} (hc : Continuous c ∧ Monotone c ∧ c 0 = 0 ∧ Tendsto c atTop atTop)
include hc

theorem clock_onto (u : ℝ≥0) : ∃ t, c t = u := by
  obtain ⟨M, hM⟩ := (hc.2.2.2.eventually_ge_atTop u).exists
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le : 0 ≤ M) hc.1.continuousOn
    (show u ∈ Icc (c 0) (c M) from ⟨by rw [hc.2.2.1]; exact zero_le, hM⟩)
  exact ⟨t, ht⟩

theorem clock_bdd (u : ℝ≥0) : BddAbove {t | c t = u} := by
  obtain ⟨M, hM⟩ := (hc.2.2.2.eventually_gt_atTop u).exists
  exact ⟨M, fun t (ht : c t = u) => not_lt.1 fun h => absurd (hc.2.1 h.le) (not_le.2 (by rw [ht]; exact hM))⟩

theorem fst'_eq (u : ℝ≥0) : c (fst' c u) = u :=
  (isClosed_eq hc.1 continuous_const).csInf_mem (clock_onto hc u) (OrderBot.bddBelow _)

theorem lst'_eq (u : ℝ≥0) : c (lst' c u) = u :=
  (isClosed_eq hc.1 continuous_const).csSup_mem (clock_onto hc u) (clock_bdd hc u)

theorem fst'_le {t u : ℝ≥0} (h : c t = u) : fst' c u ≤ t := csInf_le (OrderBot.bddBelow _) h
theorem le_lst' {t u : ℝ≥0} (h : c t = u) : t ≤ lst' c u := le_csSup (clock_bdd hc u) h

theorem fst'_le_lst' (u : ℝ≥0) : fst' c u ≤ lst' c u := fst'_le hc (lst'_eq hc u)

theorem lt_fst' {u v : ℝ≥0} (h : u < v) : lst' c u < fst' c v := by
  by_contra hn
  have := hc.2.1 (not_lt.1 hn)
  rw [fst'_eq hc, lst'_eq hc] at this
  exact absurd this (not_le.2 h)

/-- **A path which returns after each pause is continuous in the clock.** -/
theorem clock_cont {X : Type*} [PseudoMetricSpace X] {β : ℝ≥0 → X} (hβ : Continuous β) (h : ∀ u, β (fst' c u) = β (lst' c u)) :
    Continuous fun u => β (lst' c u) := by
  refine continuous_iff_continuousAt.2 fun u => Metric.continuousAt_iff'.2 fun ε hε => ?_
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuous_iff.1 hβ (lst' c u) ε hε
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuous_iff.1 hβ (fst' c u) ε hε
  have e1 : u < c (lst' c u + (δ₁ / 2).toNNReal) := by
    refine lt_of_le_of_ne ((lst'_eq hc u).symm.le.trans (hc.2.1 le_self_add)) fun e => ?_
    have := le_lst' hc e.symm
    have h3 : (0 : ℝ≥0) < (δ₁ / 2).toNNReal := Real.toNNReal_pos.2 (half_pos hδ₁)
    exact absurd this (not_le.2 (lt_add_of_pos_right _ h3))
  have r1 : ∀ᶠ v in 𝓝 u, v < c (lst' c u + (δ₁ / 2).toNNReal) := eventually_lt_nhds e1
  have r2 : ∀ᶠ v in 𝓝 u, v < u → c (fst' c u - (δ₂ / 2).toNNReal) < v := by
    rcases eq_or_ne (fst' c u) 0 with h0 | h0
    · refine Eventually.of_forall fun v hv => ?_
      have := fst'_eq hc u
      rw [h0, hc.2.2.1] at this
      rw [← this] at hv
      exact absurd hv not_lt_zero
    · have h3 : (0 : ℝ≥0) < (δ₂ / 2).toNNReal := Real.toNNReal_pos.2 (half_pos hδ₂)
      have h4 : fst' c u - (δ₂ / 2).toNNReal < fst' c u := tsub_lt_self (pos_iff_ne_zero.2 h0) h3
      have h5 : c (fst' c u - (δ₂ / 2).toNNReal) < u := by
        refine lt_of_le_of_ne ((hc.2.1 h4.le).trans (fst'_eq hc u).le) fun e => ?_
        exact absurd (fst'_le hc e) (not_le.2 h4)
      filter_upwards [eventually_gt_nhds h5] with v hv _ using hv
  filter_upwards [r1, r2] with v h3 h4
  rcases lt_trichotomy v u with k | rfl | k
  · rw [← h u]
    refine h2 _ ?_
    have a1 : lst' c v ≤ fst' c u := (lt_fst' hc k).le
    have a2 : fst' c u - (δ₂ / 2).toNNReal ≤ lst' c v := by
      by_contra hn
      have := hc.2.1 (not_le.1 hn).le
      rw [lst'_eq hc] at this
      exact absurd this (not_le.2 (h4 k))
    rw [tsub_le_iff_right, ← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ (half_pos hδ₂).le] at a2
    rw [← NNReal.coe_le_coe] at a1
    rw [NNReal.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  · rw [dist_self]; exact hε
  · rw [← h v]
    refine h1 _ ?_
    have a1 : lst' c u ≤ fst' c v := (lt_fst' hc k).le
    have a2 : fst' c v ≤ lst' c u + (δ₁ / 2).toNNReal := by
      by_contra hn
      have := hc.2.1 (not_le.1 hn).le
      rw [fst'_eq hc] at this
      exact absurd this (not_le.2 h3)
    rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ (half_pos hδ₁).le] at a2
    rw [← NNReal.coe_le_coe] at a1
    rw [NNReal.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith

theorem lst'_tendsto : Tendsto (lst' c) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [eventually_ge_atTop (c M)] with u hu
  rcases hu.eq_or_lt with e | e
  · exact le_lst' hc e
  · by_contra hn
    have := hc.2.1 (not_le.1 hn).le
    rw [lst'_eq hc] at this
    exact absurd this (not_le.2 e)

end

/-- The clock seen from the time `s`. -/
theorem shift_clock {c : ℝ≥0 → ℝ≥0} (hc : Continuous c ∧ Monotone c ∧ c 0 = 0 ∧ Tendsto c atTop atTop) (s : ℝ≥0) :
    (Continuous (fun t => c (s + t) - c s) ∧ Monotone (fun t => c (s + t) - c s) ∧ c (s + 0) - c s = 0 ∧
      Tendsto (fun t => c (s + t) - c s) atTop atTop) ∧ ∀ t, c s + (c (s + t) - c s) = c (s + t) := by
  have h1 : ∀ t, c s ≤ c (s + t) := fun t => hc.2.1 le_self_add
  refine ⟨⟨(hc.1.comp (continuous_const.add continuous_id)).sub continuous_const, fun a b h => tsub_le_tsub_right (hc.2.1 (by gcongr)) _,
    by simp, ?_⟩, fun t => add_tsub_cancel_of_le (h1 t)⟩
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [hc.2.2.2.eventually_ge_atTop (M + c s), eventually_ge_atTop 0] with t ht _
  exact le_tsub_of_add_le_right (ht.trans (hc.2.1 le_add_self))

end CriticalFK.P466
