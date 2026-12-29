import CriticalFK.P581Levels
import CriticalFK.S21DefsEvents

/-! P581: the averages of Lemma 11.1 over the probes are typical probabilities (pp. 180, 198). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P581
open I01

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval : ℕ → ℕ}
/-- The integer levels and the probes are the same set. -/
theorem levels_probes (hc : c.Valid) (S : S20.LargeParameters) :
    (S21.probeSet (S20.shellScales c S) c.aPlus c.bMinus 1 0).map Nat.castEmbedding = S20.logLevels c S := by
  obtain ⟨-,-,-,-,-,ha,hbm,hR⟩ := P398.valid_facts hc
  have hg : 0 < Real.log c.shellRatio := Real.log_pos (by
    have : (2:ℝ) ≤ c.shellRatio := by exact_mod_cast hR
    linarith)
  have hN : (0:ℝ) ≤ S.N := Nat.cast_nonneg _
  ext i
  simp only [S21.probeSet, S20.logLevels, Finset.mem_map, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc,
    Nat.castEmbedding_apply, Int.ceil_le, Int.le_floor, div_le_iff₀ hg, le_div_iff₀ hg]
  constructor
  · rintro ⟨j,⟨-,h1,h2,-⟩,rfl⟩
    change c.aPlus * (S.N:ℝ) ≤ Real.log c.shellRatio * _ at h1
    change Real.log c.shellRatio * _ ≤ c.bMinus * (S.N:ℝ) at h2
    push_cast
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨h1,h2⟩
    have h0 : 0 ≤ i := by
      have h3 : 0 ≤ (i:ℝ) * Real.log c.shellRatio := le_trans (by positivity) h1
      exact_mod_cast nonneg_of_mul_nonneg_left h3 hg
    obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le h0
    push_cast at h1 h2
    refine ⟨j,⟨?_,?_,?_,Nat.mod_one j⟩,rfl⟩
    · refine Nat.lt_succ_of_le (Nat.le_floor ?_)
      change (j:ℝ) ≤ c.exponents.b * S.N / Real.log c.shellRatio
      rw [le_div_iff₀ hg]
      exact h2.trans (mul_le_mul_of_nonneg_right hbm.le hN)
    · change c.aPlus * (S.N:ℝ) ≤ Real.log c.shellRatio * _; linarith
    · change Real.log c.shellRatio * _ ≤ c.bMinus * (S.N:ℝ); linarith

/-- The average over the probes is the typical law. -/
theorem probe_average (hc : c.Valid) (h : ∀ᶠ n in atTop, IsProbabilityMeasure
      (S20.liftedLaw c (helperExperiment c buffers s interval) n))
    (B : ℕ → ℕ → Set (HelperSample × (Fin c.moment → ℤ))) : ∀ᶠ n in atTop,
      (∑ i ∈ S21.probeSet (S20.shellScales c (s n)) c.aPlus c.bMinus 1 0,
        S20.liftedLaw c (helperExperiment c buffers s interval) n (B n i)) /
        ((S21.probeSet (S20.shellScales c (s n)) c.aPlus c.bMinus 1 0).card : ℝ≥0∞) =
      S20.typicalLaw c (helperExperiment c buffers s interval) n {z | z.1 ∈ B n z.2.toNat} := by
  filter_upwards [typical_level h] with n hn
  rw [hn, ← levels_probes hc (s n), Finset.card_map, Finset.sum_map, div_eq_mul_inv, mul_comm]
  rfl

end CriticalFK.P581
