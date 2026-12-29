import CriticalFK.F14BudgetLaw
import CriticalFK.F14Likelihood

namespace CriticalFK.F14
open scoped ENNReal

noncomputable def oneStepMass (p : ℕ) (a : Step) : ℝ≥0∞ :=
  budgetWordMass p 1 [a]

theorem one_segment_iff (p : ℕ) (a : Step) :
    IsSegmentFrom p 1 p [a] ↔ a.Valid p := by
  simp [IsSegmentFrom, InBand, show p ≤ 2 * p by omega]

theorem oneStepMass_formula (p : ℕ) (hp : 0 < p) (a : Step) :
    oneStepMass p a = if a.Valid p then
      ENNReal.ofReal criticalX ^ a.exposure * partition a.child *
        partition (a.next p) / partition p else 0 := by
  by_cases ha : a.Valid p
  · rw [oneStepMass, budgetWordMass_formula p 1 hp [a] ((one_segment_iff p a).2 ha),
      if_pos ha]
    simp only [wordExposure, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, children, List.prod_cons, List.prod_nil, mul_one, div_eq_mul_inv]
    ac_rfl
  · rw [oneStepMass, budgetWordMass_invalid p 1 hp [a]
      (fun h => ha ((one_segment_iff p a).1 h)), if_neg ha]

theorem oneStepMass_likelihood (p : ℕ) (hp : 0 < p) (a : Step) :
    oneStepMass p a = if a.Valid p then
      ENNReal.ofReal (markedRawWeight a * (criticalF (a.next p) / criticalF p)) else 0 := by
  by_cases ha : a.Valid p
  · have hfin : oneStepMass p a ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) (budgetWordMass_le_one p 1 [a])
    rw [if_pos ha, ← ENNReal.ofReal_toReal hfin]
    congr 1
    rw [oneStepMass_formula p hp a, if_pos ha, ENNReal.toReal_div,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal criticalX_pos.le, likelihood_step p a ha]
  · simp [oneStepMass_formula p hp a, ha]

theorem oneStepMass_le_one (p : ℕ) : ∑' a, oneStepMass p a ≤ 1 := by
  unfold oneStepMass
  calc
    (∑' a, budgetWordMass p 1 [a]) ≤ ∑' w, budgetWordMass p 1 w :=
      ENNReal.tsum_comp_le_tsum_of_injective (fun a b h => by simpa using h) _
    _ = ∑' d, diskMass p d := by
      unfold budgetWordMass
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro d
      rw [tsum_eq_single (runSegment p 1 d).word]
      · simp
      · intro w hw
        simp [Ne.symm hw]
    _ ≤ 1 := diskMass_sum_le_one p

theorem run_one (p : ℕ) (d : DiskCode) (hper : d.perimeter = p) (hp : 0 < p) :
    (runSegment p 1 d).word = [d.step] ∧
      (runSegment p 1 d).fillings = [d.detached, d.retained] := by
  have hn : d ≠ .point := by intro h; rw [h, DiskCode.perimeter] at hper; omega
  simp [runSegment, hper, InBand, hn, SegmentOutput.prepend, show p ≤ 2 * p by omega]

theorem oneStepMass_sum (p : ℕ) (hp : 0 < p) (hf : partition p ≠ ⊤) :
    ∑' a, oneStepMass p a = 1 := by
  unfold oneStepMass budgetWordMass
  rw [ENNReal.tsum_comm, ← diskMass_sum p hf]
  apply tsum_congr
  intro d
  by_cases hz : diskMass p d = 0
  · simp [hz]
  · have hd := diskMass_ne_zero hz
    rw [(run_one p d hd.2 hp).1, tsum_eq_single d.step]
    · simp
    · intro a ha
      simp [Ne.symm ha]

theorem oneStep_expectation (p : ℕ) (hp : 0 < p) (F : Step → ℝ≥0∞) :
    (∑' a, oneStepMass p a * F a) = ∑' d, diskMass p d * F d.step := by
  classical
  unfold oneStepMass budgetWordMass
  simp only [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro d
  by_cases hz : diskMass p d = 0
  · simp [hz]
  · have hd := diskMass_ne_zero hz
    rw [(run_one p d hd.2 hp).1, tsum_eq_single d.step]
    · simp
    · intro a ha
      simp [Ne.symm ha]

theorem oneStep_additive_moment (hf : ∀ p, partition p < ⊤)
    (p : ℕ) (hp : 0 < p) (v : DiskCode → ℝ≥0∞) :
    (∑' d, diskMass p d * (v d.detached + v d.retained)) =
      ∑' a, oneStepMass p a *
        ((∑' d, diskMass a.child d * v d) +
          (∑' d, diskMass (a.next p) d * v d)) := by
  have h := budget_additive_moment hf p 1 hp v
  rw [show (∑' w, budgetWordMass p 1 w *
      ((children p w).map (fun q => ∑' d, diskMass q d * v d)).sum) =
      ∑' d, diskMass p d *
        ((children p (runSegment p 1 d).word).map
          (fun q => ∑' e, diskMass q e * v e)).sum from
    tsum_pushforward (diskMass p) (fun d => (runSegment p 1 d).word) _] at h
  rw [oneStep_expectation p hp]
  calc
    _ = ∑' d, diskMass p d * ((runSegment p 1 d).fillings.map v).sum := by
      apply tsum_congr
      intro d
      by_cases hz : diskMass p d = 0
      · simp [hz]
      · rw [(run_one p d (diskMass_ne_zero hz).2 hp).2]
        simp
    _ = _ := h
    _ = _ := by
      apply tsum_congr
      intro d
      by_cases hz : diskMass p d = 0
      · simp [hz]
      · rw [(run_one p d (diskMass_ne_zero hz).2 hp).1]
        simp [children]

end CriticalFK.F14
