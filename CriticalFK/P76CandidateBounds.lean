import CriticalFK.P76CandidateRecursion
import CriticalFK.F03MomentConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology BigOperators

namespace CriticalFK.P76
open F03

lemma candidateCoeff_eq_normalizedMoment {A B q : ℝ} (hA : 0 < A) (hAB : A < B)
    (hmean : moment A B 1 = q) (p : ℕ) :
    candidateCoeff A B q p = normalizedMoment (q-sqrt B) (q-sqrt A) q
      (fun y => inversionDensity A B ((q-y)^2)) p := by
  rw [normalizedMoment_eq]
  have hg := cut_geometry_of_mean hA hAB hmean
  have hab : q-sqrt B ≤ q-sqrt A := by linarith [hg.1, hg.2.1]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact congrArg (fun z => z/q^p) (explicitCut_moments hA hAB hmean p).symm

theorem candidateCoeff_norm_le {A B q : ℝ} (hA : 0 < A) (hAB : A < B)
    (hq : 0 < q) (hmean : moment A B 1 = q)
    (hn : densityMass A B (inversionDensity A B) = 1) (p : ℕ) :
    ‖candidateCoeff A B q p‖ ≤ ((q-sqrt A)/q)^p := by
  let a := q-sqrt B
  let b := q-sqrt A
  let ρ : ℝ → ℝ := fun y => inversionDensity A B ((q-y)^2)
  have hg := cut_geometry_of_mean hA hAB hmean
  have hab : a ≤ b := by dsimp [a, b]; linarith [hg.1, hg.2.1]
  have hρ : Continuous ρ := (inversionDensity_continuous hA hAB).comp (by fun_prop)
  have hn' : (∫ y in Icc a b, ρ y) = 1 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    have he := explicitCut_moments hA hAB hmean 0
    simpa [pow_zero, explicitCut, a, b, ρ] using he.trans
      (show diskMoment A B q 0 = 1 by simpa [diskMoment, densityMass] using hn)
  rw [candidateCoeff_eq_normalizedMoment hA hAB hmean]
  change ‖∫ y in Icc a b, (y/q)^p*ρ y‖ ≤ (b/q)^p
  calc
    _ ≤ ∫ y in Icc a b, (b/q)^p*ρ y := by
      apply norm_integral_le_of_norm_le (hρ.integrableOn_Icc.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      have hcoord : |y/q| ≤ b/q := by
        simpa only [clampInterval_eq hy] using normalized_coordinate_bound hab hg.2.2.1 hq y
      rw [norm_mul, norm_pow, Real.norm_eq_abs,
        Real.norm_of_nonneg (inversionDensity_nonneg A B ((q-y)^2))]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hcoord p)
        (inversionDensity_nonneg A B ((q-y)^2))
    _ = _ := by rw [integral_const_mul, hn', mul_one]

theorem candidateCoeff_summable_norm {A B q : ℝ} (hA : 0 < A) (hAB : A < B)
    (hq : 0 < q) (hmean : moment A B 1 = q)
    (hn : densityMass A B (inversionDensity A B) = 1) :
    Summable (fun p => ‖candidateCoeff A B q p‖) := by
  have hg := cut_geometry_of_mean hA hAB hmean
  have hr0 : 0 ≤ (q-sqrt A)/q := div_nonneg hg.2.1.le hq.le
  have hr1 : (q-sqrt A)/q < 1 := (div_lt_one hq).mpr hg.2.2.2
  exact (summable_geometric_of_lt_one hr0 hr1).of_nonneg_of_le
    (fun _ => norm_nonneg _) (candidateCoeff_norm_le hA hAB hq hmean hn)

theorem candidateCoeff_continuousOn {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] {s : Set α} {A B q : α → ℝ}
    (ha : ContinuousOn A s) (hb : ContinuousOn B s) (hc : ContinuousOn q s)
    (hA : ∀ x ∈ s, 0 < A x) (hAB : ∀ x ∈ s, A x < B x)
    (hq : ∀ x ∈ s, q x ≠ 0) (p : ℕ) :
    ContinuousOn (fun x => candidateCoeff (A x) (B x) (q x) p) s := by
  rw [continuousOn_iff_continuous_domRestrict] at ha hb hc ⊢
  apply continuous_iff_seqContinuous.mpr
  intro u x hu
  have h := diskMoment_tendsto (fun n => hA (u n) (u n).property)
    (fun n => hAB (u n) (u n).property) ((ha.tendsto x).comp hu)
    ((hb.tendsto x).comp hu) ((hc.tendsto x).comp hu)
    (hA x x.property).le (hAB x x.property) p
  exact h.div (((hc.tendsto x).comp hu).pow p) (pow_ne_zero p (hq x x.property))

end CriticalFK.P76
