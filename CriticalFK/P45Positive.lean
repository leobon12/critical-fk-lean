import CriticalFK.P45Tube
import CriticalFK.P45QMarkov

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P45
open S31

/-- A finite tube reaches the region where the harmonic mass has uniformly positive remainder. -/
theorem positive_of_harmonic_late (h1 : S31.B1_Harmonic) (h2 : S31.B2_LateVisits) :
    S31.B6_Positive := by
  intro a ha R hR
  obtain ⟨H, hH, hhigh⟩ := high_q_bound h1 h2 (a+1) (by linarith)
  let E := brownGood 0 a (a+1) R ∩ {w | H ≤ brownRho 0 a R w (a+1)}
  have hE : MeasurableSet E := (P41.measurableSet_good _ _ _ _).inter
    (measurableSet_le measurable_const (P41.measurable_rho _ _ _ _))
  have hp : 0 < (brownLaw E).toReal :=
    ENNReal.toReal_pos (tube_high_probability ha hR (by linarith)).ne' (measure_ne_top _ _)
  have hlater : ∀ T ≥ a+1, (brownLaw E).toReal ≤ brownQ 0 a T R := by
    intro T hT
    have hi := integrable_q_rho h1 (a := a) (R := R) (by linarith : 0 < a+1) hT
    rw [q_markov (by linarith : a ≤ a+1) hT]
    calc
      _ = ∫ _w in E, (1 : ℝ) ∂brownLaw  := by simp only [setIntegral_const, smul_eq_mul, mul_one]; rfl
      _ ≤ ∫ w in E, brownQ 0 (a+1) T (brownRho 0 a R w (a+1)) ∂brownLaw := by
        apply setIntegral_mono_on (integrable_const (1 : ℝ)).integrableOn hi.integrableOn hE
        intro w hw
        exact (hH.trans hw.2).trans (hhigh _ hw.2 T hT)
      _ ≤ _ := by
        apply setIntegral_mono_set hi.integrableOn
        · exact ae_of_all _ fun w => q_nonneg (by linarith) hT _
        · exact ae_of_all _ fun w hw => hw.1
  have hall : ∀ T ≥ a, (brownLaw E).toReal ≤ brownQ 0 a T R := by
    intro T hT
    rcases le_total (a+1) T with h | h
    · exact hlater T h
    · exact (hlater (a+1) le_rfl).trans (q_antitone h1 (by linarith) hT h)
  refine hp.trans_le ?_
  apply le_csInf (range_nonempty (fun n : ℕ => brownQ 0 a (a+n) R))
  rintro x ⟨n, rfl⟩
  exact hall _ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

end CriticalFK.P45
