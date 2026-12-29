import CriticalFK.F14OneStep
import CriticalFK.F14RegularVariation

namespace CriticalFK.F14
open Filter
open scoped Topology ENNReal

theorem oneStepMass_limit
    (ha : Tendsto (fun p : ℕ => criticalF p / logProfile p) atTop (𝓝 1))
    (a : Step) : Tendsto (fun p => oneStepMass p a) atTop
      (𝓝 (ENNReal.ofReal (markedRawWeight a))) := by
  cases a with
  | bridge side j =>
    have hh := (criticalF_nat_shift ha 0 (j + 2)).const_mul
      (markedRawWeight (.bridge side j))
    simp only [mul_one] at hh
    have he := (ENNReal.continuous_ofReal.tendsto _).comp hh
    apply he.congr'
    filter_upwards [eventually_ge_atTop (2 * j + 3)] with p hp
    have hv : (Step.bridge side j).Valid p := by
      simp only [Step.Valid]
      exact ⟨by omega, by omega, by omega⟩
    rw [oneStepMass_likelihood p (by omega) _, if_pos hv]
    have hidx : p + 0 - (j + 2) = Step.next p (.bridge side j) := by
      simp only [Step.next]
      omega
    change ENNReal.ofReal (markedRawWeight (.bridge side j) *
      (criticalF (p + 0 - (j + 2)) / criticalF p)) = _
    rw [hidx]
  | face side runs =>
    by_cases hr : 0 < runs.length
    · have hh := (criticalF_nat_shift ha runs.length 2).const_mul
        (markedRawWeight (.face side runs))
      simp only [mul_one] at hh
      have he := (ENNReal.continuous_ofReal.tendsto _).comp hh
      apply he.congr'
      filter_upwards [eventually_ge_atTop (2 : ℕ)] with p hp
      have hv : (Step.face side runs).Valid p := ⟨hr, by omega⟩
      rw [oneStepMass_likelihood p (by omega) _, if_pos hv]
      rfl
    · have hz : markedRawWeight (.face side runs) = 0 := by
        simp [markedRawWeight, hr]
      rw [hz, ENNReal.ofReal_zero]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with p hp
      rw [oneStepMass_formula p (by omega)]
      simp [Step.Valid, hr]

/-- Fatou's bound uses only the partition asymptotic and exact one-step laws. -/
theorem markedRawWeight_sum_le_one
    (ha : Tendsto (fun p : ℕ => criticalF p / logProfile p) atTop (𝓝 1)) :
    (∑' a, ENNReal.ofReal (markedRawWeight a)) ≤ 1 := by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  have ht := tendsto_finset_sum s (fun a _ => oneStepMass_limit ha a)
  apply le_of_tendsto ht
  exact Eventually.of_forall fun p =>
    (ENNReal.sum_le_tsum s).trans (oneStepMass_le_one p)

end CriticalFK.F14
