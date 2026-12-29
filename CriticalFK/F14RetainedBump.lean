import CriticalFK.F14RetainedMixture
import CriticalFK.F14BumpClock
import CriticalFK.F14PointedReal

namespace CriticalFK.F14
open Real Filter
open scoped ENNReal Topology

lemma rawPairTest_ofReal (j : ℕ) (F : ℝ → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) :
    ENNReal.ofReal (rawPairTest j F) = (4 : ℝ≥0∞)⁻¹ * normalizedPartition j *
      (ENNReal.ofReal (F (-(j : ℝ) - 2)) +
        ∑' ns : List ℕ, runLaw (j + 1) ns * ENNReal.ofReal (F ((ns.sum : ℝ) - 1))) := by
  rw [runLaw_ofReal_sum _ _ (fun ns => (hF _).1) (runLaw_bounded_real_test _ F hF),
    ← ENNReal.ofReal_add (hF _).1 (tsum_nonneg fun ns => mul_nonneg ENNReal.toReal_nonneg (hF _).1)]
  rw [rawPairTest, ENNReal.ofReal_mul (div_nonneg (criticalF_pos partition_finite j).le (by norm_num)),
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
  simp only [ENNReal.ofReal_ofNat, div_eq_mul_inv, normalizedPartition]
  ring

lemma retained_bump_truncated {p s N : ℕ} (hN : 2 * N + 2 ≤ s) :
    (∑ j ∈ Finset.range N, rawPairTest j (fun z => perimeterBump p ((s : ℝ) + z))) ≤
      ∑' a, (retainedCoefficient s a).toReal * perimeterBump p (a.next s) := by
  have hspos : 0 < s := by omega
  let g : ℕ → ℝ≥0∞ := fun q => ENNReal.ofReal (perimeterBump p q)
  have he : ENNReal.ofReal (∑ j ∈ Finset.range N,
      rawPairTest j (fun z => perimeterBump p ((s : ℝ) + z))) =
      (4 : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.range N, normalizedPartition j *
        (g (s - j - 2) + ∑' ns : List ℕ, runLaw (j + 1) ns * g (s + ns.sum - 1)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => rawPairTest_nonneg j _ (fun z => perimeterBump_nonneg _ _)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [rawPairTest_ofReal j _ (fun z => ⟨perimeterBump_nonneg _ _, perimeterBump_le_one _ _⟩)]
    have hj' := Finset.mem_range.mp hj
    have hn : ((s - j - 2 : ℕ) : ℝ) = (s : ℝ) + (-(j : ℝ) - 2) := by
      rw [Nat.cast_sub (by omega : 2 ≤ s - j), Nat.cast_sub (by omega : j ≤ s)]
      push_cast
      ring
    have hn' (ns : List ℕ) : ((s + ns.sum - 1 : ℕ) : ℝ) = (s : ℝ) + ((ns.sum : ℝ) - 1) := by
      rw [Nat.cast_sub (by omega : 1 ≤ s + ns.sum)]
      push_cast
      ring
    simp only [g, hn, hn', mul_assoc]
  have hh := retained_mixture_lower s N hN g
  rw [← he] at hh
  have hr := coefficient_bounded_test (retainedCoefficient s) (retained_sum_le_one s hspos)
    (fun a => perimeterBump p (a.next s))
    (fun a => ⟨perimeterBump_nonneg _ _, perimeterBump_le_one _ _⟩)
  rw [hr.2.1]
  have hf : (∑' a, retainedCoefficient s a * g (a.next s)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤)
    apply le_trans _ (retained_sum_le_one s hspos)
    apply ENNReal.tsum_le_tsum
    intro a
    have hg : g (a.next s) ≤ 1 := by simpa [g] using ENNReal.ofReal_le_ofReal (perimeterBump_le_one p (a.next s))
    simpa using mul_le_mul_of_nonneg_left hg (show 0 ≤ retainedCoefficient s a from zero_le)
  have h := ENNReal.toReal_mono hf hh
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ => rawPairTest_nonneg j _ (fun z => perimeterBump_nonneg _ _))] at h
  exact h

lemma retained_bump_clock : ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, 32 ≤ p → ∀ s, InBand p s →
    perimeterBump p s ≤
      (∑' a, (retainedCoefficient s a).toReal * perimeterBump p (a.next s)) + C / logClock p := by
  obtain ⟨A, hA, hb⟩ := criticalF_global_log_bound criticalF_asymptotic
  refine ⟨24 * A + 24, by positivity, ?_⟩
  intro p hp s hs
  have hn : 2 * (p / 8) + 2 ≤ s := by have := hs.1; omega
  exact (raw_bump_clock_lower hA.le hb hp s).trans
    (add_le_add_left (retained_bump_truncated (p := p) hn) _)

end CriticalFK.F14
