import CriticalFK.F10Landing
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The lattice record estimate from the two analytic inputs still needed:
normalization of (5.1), and its eventual superharmonic barrier inequality.
This is a reduction theorem, not an unconditional proof of Lemma 11.6. -/
noncomputable section
open scoped ENNReal BigOperators
namespace CriticalFK.F10

theorem recordIn_iff_landingEvent {n : ℕ} (v : Fin n → ℤ)
    (x w : ℤ) (hxw : w < x) :
    recordIn v x w ↔ LandingEvent v (x + w) (2 * w) := by
  rw [recordIn_iff_first_descent v x w (by exact_mod_cast hxw)]
  constructor
  · rintro ⟨t, ht0, htn, h0, hb, hbefore⟩
    refine ⟨t, htn, ?_, ?_, ?_⟩
    · exact_mod_cast h0
    · exact_mod_cast hb
    · intro u hu
      exact_mod_cast hbefore u hu
  · rintro ⟨t, htn, h0, hb, hbefore⟩
    have ht0 : 0 < t := by
      by_contra h
      have : t = 0 := by omega
      simp [this] at hb
      omega
    refine ⟨t, ht0, htn, ?_, ?_, ?_⟩
    · exact_mod_cast h0
    · exact_mod_cast hb
    · intro u hu
      exact_mod_cast hbefore u hu

/-- Explicit comparison of the barrier ratio with the power in Lemma 11.6. -/
theorem recordBarrier_ratio_le {lambda : ℝ} (hlambda : 0 ≤ lambda)
    {x w : ℤ} (hw : 1 ≤ w) (hx : 4 * w ≤ x) :
    recordBarrier lambda (x + w) / recordBarrier lambda (2 * w) ≤
      ENNReal.ofReal ((3 : ℝ) ^ lambda * ((w : ℝ) / (x : ℝ)) ^ lambda) := by
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hx' : 4 * (w : ℝ) ≤ x := by exact_mod_cast hx
  have hxp : (0 : ℝ) < x := by linarith
  have hwp : (0 : ℝ) < w := by linarith
  have hA : 0 < 1 + ((x + w : ℤ) : ℝ) := by push_cast; linarith
  have hB : 0 < 1 + ((2 * w : ℤ) : ℝ) := by push_cast; linarith
  have hxw : 0 ≤ x + w := by omega
  have h2w : 0 ≤ 2 * w := by omega
  simp only [recordBarrier, if_pos hxw, if_pos h2w]
  rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hB _)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_neg hA.le, Real.rpow_neg hB.le, inv_div_inv,
    ← Real.div_rpow hB.le hA.le]
  calc
    ((1 + ((2 * w : ℤ) : ℝ)) / (1 + ((x + w : ℤ) : ℝ))) ^ lambda ≤
        (3 * ((w : ℝ) / (x : ℝ))) ^ lambda := by
      apply Real.rpow_le_rpow (by positivity) _ hlambda
      rw [← mul_div_assoc, div_le_div_iff₀ hA hxp]
      push_cast
      nlinarith [mul_nonneg (show 0 ≤ (w : ℝ) - 1 by linarith) hxp.le]
    _ = _ := Real.mul_rpow (by norm_num) (by positivity)

/-- A complete integer-target reduction of the single descending-record bound.
The two hypotheses are explicit open inputs, not packaged into a walk structure. -/
theorem descending_record_bound_of_superharmonic
    (hnorm : (∑' z : ℤ, rawWeight z) = 1)
    {lambda : ℝ} (hlambda : 0 ≤ lambda) {x w : ℤ} (hw : 1 ≤ w) (hx : 4 * w ≤ x)
    (hsuper : ∀ s : ℤ, 2 * w < s →
      (∑' z : ℤ, rawWeight z * recordBarrier lambda (s + z)) ≤ recordBarrier lambda s) :
    recordMass x w ≤
      ENNReal.ofReal ((3 : ℝ) ^ lambda * ((w : ℝ) / (x : ℝ)) ^ lambda) := by
  have heq : recordMass x w = ⨆ n, firstLandingMass rawWeight (2 * w) n (x + w) := by
    unfold recordMass
    congr 1
    funext n
    rw [← wordMass_landingEvent rawWeight hnorm]
    unfold wordMass
    apply tsum_congr
    intro v
    classical
    exact congrArg (fun P : Prop => if P then wordWeight rawWeight v else 0)
      (propext (recordIn_iff_landingEvent v x w (by omega)))
  rw [heq]
  exact (firstLandingMass_le_barrier_ratio rawWeight hlambda (by omega) hsuper _).trans
    (recordBarrier_ratio_le hlambda hw hx)

#print axioms recordBarrier_ratio_le
#print axioms descending_record_bound_of_superharmonic
end CriticalFK.F10
