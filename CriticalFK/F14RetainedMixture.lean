import CriticalFK.F14PointedRecursion
import CriticalFK.F14RawMixture

namespace CriticalFK.F14
open scoped ENNReal

lemma retainedCoefficient_raw {s : ℕ} {a : Step} (ha : a.Valid s) :
    retainedCoefficient s a = ENNReal.ofReal (markedRawWeight a) := by
  rw [retainedCoefficient, if_pos ha, rawWeight_ennreal ha]

lemma retained_face_sum (s : ℕ) (hs : 0 < s) (g : ℕ → ℝ≥0∞) :
    (∑' side, ∑' runs, retainedCoefficient s (.face side runs) * g ((Step.face side runs).next s)) =
      (4 : ℝ≥0∞)⁻¹ * ∑' j, normalizedPartition j *
        ∑' ns : List ℕ, runLaw (j + 1) ns * g (s + ns.sum - 1) := by
  have hz (side : Side) : retainedCoefficient s (.face side []) * g ((Step.face side []).next s) = 0 := by
    simp [retainedCoefficient, Step.Valid]
  have he (side : Side) (n : ℕ) (ns : List ℕ) :
      retainedCoefficient s (.face side (n :: ns)) * g ((Step.face side (n :: ns)).next s) =
        bridgeScale * (runWeight (n :: ns) * (normalizedPartition (n + ns.sum) * g (s + ns.length - 1))) := by
    have hv : (Step.face side (n :: ns)).Valid s := by simp only [Step.Valid, List.length_cons]; omega
    simp only [retainedCoefficient, if_pos hv, Step.exposure, Step.child, Step.next,
      List.length_cons, List.sum_cons, runWeight]
    rw [show s + (ns.length + 1) - 2 = s + ns.length - 1 by omega]
    ring
  have hcons (side : Side) := tsum_list_cons
    (fun ns => retainedCoefficient s (.face side ns) * g ((Step.face side ns).next s)) (hz side)
  simp_rw [hcons, he, ENNReal.tsum_mul_left]
  rw [tsum_side, show ∀ x : ℝ≥0∞, x + x = 2 * x by intro x; ring, ← mul_assoc, mul_comm bridgeScale 2, bridgeScale_quarter]
  congr 1
  rw [run_inner_outer_mixture (fun j k => normalizedPartition j * g (s + k - 1))]
  apply tsum_congr
  intro j
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun ns => by ring

lemma retained_bridge_lower (s N : ℕ) (hN : 2 * N + 2 ≤ s) (g : ℕ → ℝ≥0∞) :
    (4 : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.range N, normalizedPartition j * g (s - j - 2) ≤
      ∑' side, ∑' j, retainedCoefficient s (.bridge side j) * g ((Step.bridge side j).next s) := by
  have he (side : Side) (j : ℕ) (hj : j ∈ Finset.range N) :
      retainedCoefficient s (.bridge side j) * g ((Step.bridge side j).next s) =
        bridgeScale * normalizedPartition j * g (s - j - 2) := by
    have hv : (Step.bridge side j).Valid s := by
      simp only [Step.Valid]
      have := Finset.mem_range.mp hj
      exact ⟨by omega, by omega, by omega⟩
    simp [retainedCoefficient, hv, Step.exposure, Step.child, Step.next]
  have hb (side : Side) :
      bridgeScale * ∑ j ∈ Finset.range N, normalizedPartition j * g (s - j - 2) ≤
        ∑' j, retainedCoefficient s (.bridge side j) * g ((Step.bridge side j).next s) := by
    calc
      _ = ∑ j ∈ Finset.range N, retainedCoefficient s (.bridge side j) * g ((Step.bridge side j).next s) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [he side j hj, mul_assoc]
      _ ≤ _ := ENNReal.sum_le_tsum _
  rw [tsum_side]
  have h := add_le_add (hb .left) (hb .right)
  have hc : ∀ x : ℝ≥0∞, bridgeScale * x + bridgeScale * x = (4 : ℝ≥0∞)⁻¹ * x := by
    intro x
    rw [← add_mul, show bridgeScale + bridgeScale = 2 * bridgeScale by ring, bridgeScale_quarter]
  rwa [hc] at h

lemma retained_mixture_lower (s N : ℕ) (hN : 2 * N + 2 ≤ s) (g : ℕ → ℝ≥0∞) :
    (4 : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.range N, normalizedPartition j *
      (g (s - j - 2) + ∑' ns : List ℕ, runLaw (j + 1) ns * g (s + ns.sum - 1)) ≤
      ∑' a, retainedCoefficient s a * g (a.next s) := by
  rw [tsum_step, retained_face_sum s (by omega)]
  have hb := retained_bridge_lower s N hN g
  have hf := mul_le_mul_of_nonneg_left (ENNReal.sum_le_tsum (f := fun j => normalizedPartition j *
    ∑' ns : List ℕ, runLaw (j + 1) ns * g (s + ns.sum - 1)) (Finset.range N))
    (show (0 : ℝ≥0∞) ≤ 4⁻¹ from zero_le)
  simpa only [mul_add, Finset.sum_add_distrib, mul_add] using add_le_add hb hf

end CriticalFK.F14
