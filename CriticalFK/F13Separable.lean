import CriticalFK.F13RationalApprox
import CriticalFK.F13Approximation

open Set Filter Topology TopologicalSpace MeasureTheory Metric

namespace CriticalFK.F13

theorem finite_rational_approximation (X : CompactMM.{0}) [Finite X]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∃ q : RationalData n, ghpDist X.measure q.space.measure < ε := by
  classical
  letI := Fintype.ofFinite X
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := X))
  let e : Fin (n + 1) ≃ X := (Fintype.equivFinOfCardEq hn).symm
  have hd : (0 : ℝ) < n + 2 := by positivity
  obtain ⟨c, hc, hcε⟩ := exists_rat_btwn (div_pos hε hd)
  have hc' : (0 : ℚ) < c := by exact_mod_cast hc
  refine ⟨n, roundedData X e c hc', (roundedData_approx X e c hc').trans_lt ?_⟩
  simpa only [mul_comm] using (lt_div_iff₀ hd).mp hcε

theorem rational_approximation (X : CompactMM.{0}) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∃ q : RationalData n, ghpDist X.measure q.space.measure < ε := by
  obtain ⟨Y, hY, hXY⟩ := finite_approximation X (half_pos hε)
  letI := hY
  obtain ⟨n, q, hq⟩ := finite_rational_approximation Y (half_pos hε)
  refine ⟨n, q, (ghpDist_triangle X Y q.space).trans_lt ?_⟩
  linarith

/-- Rational distances and rational masses form a countable dense family. -/
theorem rational_dense_core : DenseRange (fun q : Σ n, RationalData n => toGHPspace q.2.space) := by
  apply Metric.denseRange_iff.mpr
  intro x ε hε
  induction x using Quotient.inductionOn with
  | _ X =>
    obtain ⟨n, q, hq⟩ := rational_approximation X hε
    exact ⟨⟨n, q⟩, by
      change ghpDist X.measure q.space.measure < ε
      exact hq⟩

theorem ghp_separable_core : SeparableSpace GHPspace.{0} :=
  SeparableSpace.of_denseRange _ rational_dense_core

attribute [instance] ghp_separable_core

end CriticalFK.F13
