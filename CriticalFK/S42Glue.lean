import CriticalFK.S42Statements
import CriticalFK.S41StatementsBeads
import CriticalFK.S41StatementsSecond

/-! # S42, glue with the surfaces of S41 (proved) -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.S42

theorem near_two : S41.Near 2 :=
  ⟨by rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num), le_rfl⟩

theorem beadWeight_two : S41.beadWeight 2 = 3 := by norm_num [S41.beadWeight]

/-- The masses of the surfaces satisfy `Masses`. -/
theorem masses_of (h1 : S41.Q3_density) (h2 : S41.Q3_exponent) (h3 : S41.C2_masses) :
    ∃ c, Masses S41.n1 S41.n3 c := by
  obtain ⟨-, hs, hh, -⟩ := h1 S41.beadWeight (Or.inr rfl) 2 near_two
  rw [beadWeight_two] at hs hh
  obtain ⟨c, hc0, hct, hc⟩ := h3
  refine ⟨c.toReal, ⟨?_, ?_, ?_, ?_, ?_, ENNReal.toReal_pos hc0.ne' hct.ne, ?_⟩⟩
  · exact Measure.measurable_rnDeriv _ _
  · exact Measure.measurable_rnDeriv _ _
  · exact hs.mono fun p hp => hp.2.2
  · intro t ht
    refine (hh t ht).mono fun p hp => ?_
    have : (-2 : ℝ) - S41.rate 2 3 = -5 / 2 := by rw [S41.rate_two_three]; norm_num
    rw [this] at hp
    exact hp
  · intro α β hα hβ h
    obtain ⟨Φ, h0, -, -, h5, h6⟩ := h2 α β hα hβ h
    exact ⟨Φ, h0, h5, h6⟩
  · rw [ENNReal.ofReal_toReal hct.ne]
    exact hc

end CriticalFK.S42
