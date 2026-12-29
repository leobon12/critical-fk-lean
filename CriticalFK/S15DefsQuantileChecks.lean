import CriticalFK.S15DefsChecks
import Mathlib.Tactic.Positivity

noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.S15

/-- An atom has its actual value as canonical lower quantile, including ε=1.
The factor-two slack in D8.3-quantile therefore does not assume a continuous CDF. -/
theorem lowerQuantile_atom_one (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    lowerQuantile (Measure.dirac () : Measure Unit) (fun _ => 1) ε = 1 := by
  unfold lowerQuantile
  have hset : {t : ℝ | 0 < t ∧ ENNReal.ofReal ε ≤
      (Measure.dirac () : Measure Unit) {ω | (1 : ℝ≥0∞) ≤ ENNReal.ofReal t}} = Ici 1 := by
    ext t
    constructor
    · rintro ⟨ht, hp⟩
      by_contra h
      have ht1 : t < 1 := lt_of_not_ge h
      have he : {ω : Unit | (1 : ℝ≥0∞) ≤ ENNReal.ofReal t} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        have hlt : ENNReal.ofReal t < 1 := by
          rw [← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ht1
        exact not_le_of_gt hlt
      rw [he, measure_empty] at hp
      exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hε)) hp
    · intro ht
      change (1 : ℝ) ≤ t at ht
      refine ⟨lt_of_lt_of_le zero_lt_one ht, ?_⟩
      have he : {ω : Unit | (1 : ℝ≥0∞) ≤ ENNReal.ofReal t} = univ := by
        ext ω
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ht
      rw [he, measure_univ]
      exact_mod_cast hε1
  rw [hset, csInf_Ici]

#print axioms lowerQuantile_atom_one
end CriticalFK.S15
