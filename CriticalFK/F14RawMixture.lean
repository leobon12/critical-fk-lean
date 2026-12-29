import CriticalFK.F14TotalNormalization
import CriticalFK.F14RunCentered

namespace CriticalFK.F14
open scoped ENNReal

/-- Stars-and-bars duality with both statistics retained. -/
theorem sum_run_duality_two (H : ℕ → ℕ → ℝ≥0∞) :
    (∑' n : ℕ, ∑' ns : List ℕ,
      runWeight (n :: ns) * H (n + ns.sum) ns.length) =
      ∑' n : ℕ, ∑' ns : List ℕ,
        runWeight (n :: ns) * H ns.length (n + ns.sum) := by
  rw [← ENNReal.tsum_prod, ← ENNReal.tsum_prod]
  have h := dualRunsEquiv.tsum_eq
    (fun x : ℕ × List ℕ => runWeight (x.1 :: x.2) *
      H (x.1 + x.2.sum) x.2.length)
  calc
    _ = ∑' x : ℕ × List ℕ,
        runWeight ((dualRuns x).1 :: (dualRuns x).2) *
          H ((dualRuns x).1 + (dualRuns x).2.sum) (dualRuns x).2.length := h.symm
    _ = _ := tsum_congr fun x => by
      rw [runWeight_dual, (dualRuns_counts x).1, (dualRuns_counts x).2]

/-- Disintegration of nonempty run vectors by their number of runs. -/
theorem runLaw_nonempty_disintegration (H : ℕ → ℕ → ℝ≥0∞) :
    (∑' n : ℕ, ∑' ns : List ℕ,
      runWeight (n :: ns) * H ns.length (n + ns.sum)) =
      ∑' j : ℕ, ∑' ns : List ℕ, runLaw (j + 1) ns * H j ns.sum := by
  have hnil (j : ℕ) : runLaw (j + 1) [] * H j [].sum = 0 := by
    rw [runLaw_nil, zero_mul]
  have hcons (j : ℕ) := tsum_list_cons
    (fun ns : List ℕ => runLaw (j + 1) ns * H j ns.sum) (hnil j)
  simp_rw [hcons]
  conv_rhs => rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro n
  conv_rhs => rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro ns
  rw [tsum_eq_single ns.length]
  · simp [runLaw_eq]
  · intro j hj
    simp [runLaw_eq, Ne.symm hj]

/-- A positive face's outer excess is a geometric sum with one more run
than its inner perimeter, after averaging over the marks. -/
theorem run_inner_outer_mixture (H : ℕ → ℕ → ℝ≥0∞) :
    (∑' n : ℕ, ∑' ns : List ℕ,
      runWeight (n :: ns) * H (n + ns.sum) ns.length) =
      ∑' j : ℕ, ∑' ns : List ℕ, runLaw (j + 1) ns * H j ns.sum := by
  rw [sum_run_duality_two, runLaw_nonempty_disintegration]

/-- Exact mixture formula for the unrestricted signed perimeter increment.
The mixing perimeter has mass `f j / 2`, and the two signs are fair. -/
theorem raw_increment_mixture (H : ℤ → ℝ≥0∞) :
    (∑' a : Step, ENNReal.ofReal (markedRawWeight a) * H a.increment) =
      (4 : ℝ≥0∞)⁻¹ * ∑' j : ℕ, normalizedPartition j *
        (H (-(j : ℤ) - 2) +
          ∑' ns : List ℕ, runLaw (j + 1) ns * H ((ns.sum : ℤ) - 1)) := by
  have hb (s : Side) (j : ℕ) :
      ENNReal.ofReal (markedRawWeight (.bridge s j)) * H (Step.bridge s j).increment =
        bridgeScale * normalizedPartition j * H (-(j : ℤ) - 2) := by
    simp only [markedRawWeight, Step.increment, ENNReal.ofReal_mul (sq_nonneg _)]
    rfl
  have hf (s : Side) (n : ℕ) (ns : List ℕ) :
      ENNReal.ofReal (markedRawWeight (.face s (n :: ns))) *
          H (Step.face s (n :: ns)).increment =
        bridgeScale * (runWeight (n :: ns) *
          (normalizedPartition (n + ns.sum) * H ((ns.length : ℤ) - 1))) := by
    have hv : (Step.face s (n :: ns)).Valid 1 := by
      simp only [Step.Valid, List.length_cons]
      omega
    rw [rawWeight_ennreal hv]
    simp only [Step.exposure, Step.child, Step.increment, List.length_cons,
      List.sum_cons, Nat.cast_add, Nat.cast_one]
    have he : (ns.length : ℤ) + 1 - 2 = ns.length - 1 := by omega
    rw [he]
    simp only [runWeight, List.length_cons, List.sum_cons]
    ring
  have hz (s : Side) : ENNReal.ofReal (markedRawWeight (.face s [])) *
      H (Step.face s []).increment = 0 := by simp [markedRawWeight]
  rw [tsum_step]
  have hcons (s : Side) := tsum_list_cons
    (fun ns : List ℕ => ENNReal.ofReal (markedRawWeight (.face s ns)) *
      H (Step.face s ns).increment) (hz s)
  simp_rw [hb, hcons, hf, ENNReal.tsum_mul_left]
  rw [tsum_side, tsum_side]
  have hm := run_inner_outer_mixture
    (fun j k => normalizedPartition j * H ((k : ℤ) - 1))
  rw [hm]
  have he (j : ℕ) :
      (∑' ns : List ℕ, runLaw (j + 1) ns *
        (normalizedPartition j * H ((ns.sum : ℤ) - 1))) =
      normalizedPartition j * ∑' ns : List ℕ,
        runLaw (j + 1) ns * H ((ns.sum : ℤ) - 1) := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun ns => by ring
  simp_rw [he]
  rw [bridgeScale_eq]
  have hc : (8 : ℝ≥0∞)⁻¹ + 8⁻¹ = 4⁻¹ := by
    have h8 : (8 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 8 : ℝ) := by
      norm_num [ENNReal.ofReal_div_of_pos]
    rw [h8, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num [ENNReal.ofReal_div_of_pos]
  calc
    _ = ((8 : ℝ≥0∞)⁻¹ + 8⁻¹) * ∑' j : ℕ, normalizedPartition j *
        (H (-(j : ℤ) - 2) +
          ∑' ns : List ℕ, runLaw (j + 1) ns * H ((ns.sum : ℤ) - 1)) := by
      simp only [mul_add, mul_assoc, ENNReal.tsum_add, ENNReal.tsum_mul_left]
      ring
    _ = _ := by rw [hc]

end CriticalFK.F14
