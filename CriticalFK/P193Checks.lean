import CriticalFK.P193Adjustment
import CriticalFK.P49TripleLaw
import Mathlib.Probability.Independence.Basic

/-! Definition checks: the actual area-mark law is iid, with the expected
marginals, and its zero and atomic cases have their intended values. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P193

theorem threeAreaMarks_iid (μ : Measure ST3.Sphere) [IsProbabilityMeasure μ] :
    iIndepFun (fun i : Fin 3 => fun p : Fin 3 → ST3.Sphere => p i)
      (ST2.threeAreaMarks μ) := by
  rw [P49.threeAreaMarks_eq_pi]
  exact iIndepFun_pi (fun _ => measurable_id.aemeasurable)

theorem threeAreaMarks_marginal (μ : Measure ST3.Sphere) [IsProbabilityMeasure μ]
    (i : Fin 3) : (ST2.threeAreaMarks μ).map (fun p => p i) = μ := by
  rw [P49.threeAreaMarks_eq_pi]
  exact (measurePreserving_eval (fun _ : Fin 3 => μ) i).map_eq

theorem threeAreaMarks_zero :
    ST2.threeAreaMarks (0 : Measure ST3.Sphere) = 0 := by
  simp [ST2.threeAreaMarks]

theorem threeAreaMarks_dirac (z : ST3.Sphere) :
    ST2.threeAreaMarks (Measure.dirac z) = Measure.dirac (fun _ : Fin 3 => z) := by
  simp only [ST2.threeAreaMarks, Measure.dirac_prod_dirac, Measure.map_dirac]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem dirac_marks_not_distinct (z : ST3.Sphere) :
    ¬ ∀ᵐ p ∂ST2.threeAreaMarks (Measure.dirac z), Function.Injective p := by
  rw [threeAreaMarks_dirac, ae_dirac_iff]
  · intro h
    exact (by decide : (0 : Fin 3) ≠ 1) (h rfl)
  · exact P49.measurableSet_distinct

end CriticalFK.P193
