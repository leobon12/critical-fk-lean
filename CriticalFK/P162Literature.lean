import CriticalFK.S08StatementsCauchy

/-!
The specialized probability-theory obligation used on p.73 of
`paper/paper.pdf`, in the proof of Lemma 5.10: the unnamed iid Poisson
limit, compensated small-jump estimate, and assembly in vector J1.
The paper supplies no
precise external theorem or page for this argument. Consequently this
file records a closed proposition, not an imported or assumed theorem.
Its closed proof is `P162.MarkedCauchyInvariance_proof` in
`P162LiteratureProof.lean`. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162
open S08

/-- Marked iid domain of attraction in exactly the clock and vector J1
carrier needed on p.73. The signed truncation condition permits an
infinite first absolute moment. Both signs have the same leading tail;
the marks are mutually exclusive in each discrete increment. -/
def MarkedCauchyInvariance : Prop :=
  ∀ q : ℤ → ℝ, (∀ d, 0 ≤ q d) →
  ∀ μ : Measure RawSequence, IsProbabilityMeasure μ →
  (∀ n, μ.map (fun w (i : Fin n) => w i) =
    Measure.pi (fun _ : Fin n =>
      Measure.sum (fun a : RawMove => ENNReal.ofReal (q a.2) • Measure.dirac a))) →
  (∀ sign : Bool, Tendsto (fun j : ℕ =>
    q (if sign then (j : ℤ) else -(j : ℤ)) /
      (Real.log j / (Real.pi ^ 2 * (j : ℝ) ^ 2))) atTop (𝓝 1)) →
  (∃ C : ℝ, 0 < C ∧ ∀ K : ℕ,
    |∑ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (d : ℝ) * q d| ≤ C ∧
    (∑ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (d : ℝ) ^ 2 * q d) ≤
      C * K * Real.log (K + 2)) →
  ∀ P : ℕ → ℝ, (∀ n, 1 < P n) → Tendsto P atTop atTop →
  ∀ z : ℕ → ℝ × ℝ, ∀ z₀, Tendsto z atTop (𝓝 z₀) →
    S03.WeakLimit (fun n => μ.map (rawSequencePath (P n) (z n)))
      (rawLimitLaw z₀)

end CriticalFK.P162
