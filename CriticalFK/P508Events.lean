import CriticalFK.P508Placement

/-! Separate the cardinality and coverage obligations in approximation.
Coverage retains all original darts, including the central ring. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P508
open I01

def coarseCount (n K M : ℕ) : Set (FiniteSample n) :=
  {x | ((sphereTrunks x).filter (fun t => t.band ≤ K)).length ≤ M}

def coarseCover (n : ℕ) (ε : ℝ) (K : ℕ) : Set (FiniteSample n) :=
  {x | ∀ u : S19.FiniteDart n, ∃ i : Fin (sphereTrunks x).length,
    (sphereTrunks x)[i].band ≤ K ∧
      ∃ t ∈ Icc 0 (sphereTrunks x)[i].lifetime,
        S19.primalDistance x.1 u ((trunkReader x.2 n).blue x.1 i t) ≤ ε * b n}

theorem trunkApproximation_eq (n : ℕ) (ε : ℝ) (K M : ℕ) :
    trunkApproximation n ε K M = coarseCount n K M ∩ coarseCover n ε K := rfl

theorem approximation_failure_le (n : ℕ) (ε : ℝ) (K M : ℕ) :
    finiteLaw n (trunkApproximation n ε K M)ᶜ ≤
      finiteLaw n (coarseCount n K M)ᶜ + finiteLaw n (coarseCover n ε K)ᶜ := by
  rw [trunkApproximation_eq, compl_inter]
  exact measure_union_le _ _

def diameterFailure (n : ℕ) (β C : ℝ) : Set (FiniteSample n) :=
  {x | ∃ i : Fin (sphereTrunks x).length,
    ∃ u ∈ Icc 0 (sphereTrunks x)[i].lifetime,
    ∃ v ∈ Icc 0 (sphereTrunks x)[i].lifetime,
      C * b n * Real.exp (-β * (sphereTrunks x)[i].band) <
        S19.primalDistance x.1 ((trunkReader x.2 n).blue x.1 i u)
          ((trunkReader x.2 n).blue x.1 i v)}

def timeFailure (n K : ℕ) (ε r : ℝ) : Set (FiniteSample n) :=
  {x | ∃ i : Fin (sphereTrunks x).length,
    (sphereTrunks x)[i].band ≤ K ∧
    ∃ u ∈ Icc 0 (sphereTrunks x)[i].lifetime,
    ∃ v ∈ Icc 0 (sphereTrunks x)[i].lifetime, |u-v| ≤ r ∧
      ε * b n < S19.primalDistance x.1 ((trunkReader x.2 n).blue x.1 i u)
        ((trunkReader x.2 n).blue x.1 i v)}

end CriticalFK.P508
