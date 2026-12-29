import CriticalFK.F04SubordinateIncrements
import CriticalFK.F04CadlagLaw

/-! # The raw symmetric Cauchy pair exists.

Two independent copies of a Brownian motion run at an independent half-stable
clock yield the pair. Spatial multiplication by `π/2` gives exactly the paper's
Lévy measure `du/(2u²)`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04

theorem raw_cauchy_exists : ∃ P : Measure CadlagPath, IsCauchyPairLaw P := by
  obtain ⟨Ω, mΩ, P, T, hP, hT⟩ := Subordination.half_stable_clock_exists
  letI := mΩ
  letI := hP
  let R := P.prod MoT.Lev.wiener
  let Y : ℝ≥0 → Ω × Subordination.BrownianPath → ℝ :=
    fun t p => (Real.pi / 2) * Subordination.run T t p
  have hm : ∀ t, Measurable (Y t) :=
    fun t => (Subordination.measurable_run hT.meas t).const_mul _
  have hY : MoT.Lev.IsLevy Y R := Transfer.levy_scale (Subordination.run_levy hT) _
  have hYlaw : ∀ t, HasLaw (Y t) (cauchyMeasure 0 (cauchyTimeScale t)) R := fun t =>
    Subordination.scaled_run_law hT ⟨Real.pi / 2, by positivity⟩ t
  let X : ℝ≥0 → (Ω × Subordination.BrownianPath) × (Ω × Subordination.BrownianPath) → ℝ × ℝ :=
    fun t p => (Y t p.1, Y t p.2)
  have hmX : ∀ t, Measurable (X t) := fun t =>
    ((hm t).comp measurable_fst).prodMk ((hm t).comp measurable_snd)
  have hL : MoT.Lev.IsLevy (fun t p => (X t p).1) (R.prod R) :=
    Transfer.levy_pullback hY hm measurePreserving_fst
  have hR : MoT.Lev.IsLevy (fun t p => (X t p).2) (R.prod R) :=
    Transfer.levy_pullback hY hm measurePreserving_snd
  have hi : IndepFun (fun p t => (X t p).1) (fun p t => (X t p).2) (R.prod R) :=
    indepFun_prod (Measurable.of_eval hm) (Measurable.of_eval hm)
  exact CanonicalLaw.pair_law hmX hL hR hi
    (fun t => (hYlaw t).comp measurePreserving_fst.hasLaw)
    (fun t => (hYlaw t).comp measurePreserving_snd.hasLaw)

#print axioms raw_cauchy_exists

end CriticalFK.F04
