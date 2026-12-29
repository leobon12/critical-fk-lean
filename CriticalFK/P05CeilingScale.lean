import CriticalFK.P05CircleMoment
import Mathlib.Analysis.PSeries

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open LQGMetric DFGPS
namespace CriticalFK.P05

def ceilingRadius (n : ℕ) : ℝ := Real.exp (-(((n : ℝ) + 3) * Real.log 2))
def ceilingTime (n : ℕ) : ℝ≥0 :=
  ⟨((n : ℝ) + 1) * Real.log 2, by positivity⟩

lemma ceilingRadius_pos (n : ℕ) : 0 < ceilingRadius n := Real.exp_pos _
lemma ceilingRadius_le_one (n : ℕ) : ceilingRadius n ≤ 1 := by
  apply Real.exp_le_one_iff.2
  exact neg_nonpos.2 (by positivity)
lemma ceilingTime_pos (n : ℕ) : 0 < ceilingTime n := by
  change 0 < ((n : ℝ) + 1) * Real.log 2
  positivity
lemma ceilingRadius_time (n : ℕ) :
    4 * ceilingRadius n = Real.exp (-(ceilingTime n : ℝ)) := by
  have he : Real.exp (2 * Real.log 2) = 4 := by
    rw [show 2 * Real.log 2 = Real.log 2 + Real.log 2 by ring,
      Real.exp_add, Real.exp_log (by norm_num)]
    norm_num
  rw [← he, ceilingRadius, ← Real.exp_add]
  congr 1
  change 2 * Real.log 2 - (((n : ℝ) + 3) * Real.log 2) =
    -(((n : ℝ) + 1) * Real.log 2)
  ring

lemma ceilingRadius_interval {n : ℕ} {t : ℝ}
    (ht : t ∈ Icc (((n : ℝ) + 3) * Real.log 2) (((n : ℝ) + 4) * Real.log 2)) :
    ceilingRadius n / 2 ≤ Real.exp (-t) ∧ Real.exp (-t) ≤ ceilingRadius n := by
  constructor
  · have he : ceilingRadius n / 2 = Real.exp (-(((n : ℝ) + 4) * Real.log 2)) := by
      rw [show -(((n : ℝ) + 4) * Real.log 2) =
        -(((n : ℝ) + 3) * Real.log 2) - Real.log 2 by ring,
        Real.exp_sub, Real.exp_log (by norm_num)]
      rfl
    rw [he]
    exact Real.exp_le_exp.2 (neg_le_neg ht.2)
  · exact Real.exp_le_exp.2 (neg_le_neg ht.1)

lemma ceilingRadius_cancel (n : ℕ) :
    (ceilingRadius n)⁻¹ ^ 2 * Real.exp (-2 * (ceilingTime n : ℝ)) = 16 := by
  have he := ceilingRadius_time n
  have ht : Real.exp (-2 * (ceilingTime n : ℝ)) = (4 * ceilingRadius n) ^ 2 := by
    rw [show -2 * (ceilingTime n : ℝ) =
      -(ceilingTime n : ℝ) + -(ceilingTime n : ℝ) by ring, Real.exp_add, ← he]
    ring
  rw [ht]
  field_simp [(ceilingRadius_pos n).ne']
  <;> ring

lemma circleBlock_dominates {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}
    (hH : IsCircleAvgVersion h P H) {ρ ε : ℝ} (hρ : 0 < ρ)
    (hε : ρ / 2 ≤ ε ∧ ε ≤ ρ) {x w : ℂ} (hx : ‖x - w‖ ≤ ρ) (ω : Ω) :
    H ε x ω - H (4 * ρ) w ω ≤ blockSup H ρ w 1 ω := by
  let i : BlkIdx 1 := ⟨(ε / ρ, ρ⁻¹ • (x - w)), by
    constructor
    · constructor
      · change (1 / 2 : ℝ) ≤ ε / ρ
        rw [le_div_iff₀ hρ]
        linarith [hε.1]
      · change ε / ρ ≤ 1
        exact (div_le_one hρ).2 hε.2
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le)]
      exact (mul_le_mul_of_nonneg_left hx (inv_nonneg.2 hρ.le)).trans (by simp [hρ.ne'])⟩
  have hi : circleBlock H ρ w i ω = H ε x ω - H (4 * ρ) w ω := by
    change H (ρ * (ε / ρ)) (w + ρ • (ρ⁻¹ • (x - w))) ω - H (4 * ρ) w ω = _
    rw [mul_div_cancel₀ _ hρ.ne', smul_inv_smul₀ hρ.ne', add_sub_cancel]
  rw [← hi]
  exact (le_abs_self _).trans (le_ciSup
    (isCompact_range (circleBlock_cont hH hρ w 1 ω).abs).bddAbove i)

end CriticalFK.P05
