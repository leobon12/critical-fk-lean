import CriticalFK.F05Defs
import GMCTilings.Skorokhod.Topology
import Mathlib.MeasureTheory.Constructions.Pi

/-! The bridge target uses the Borel sigma algebra of the local Skorokhod J1
space, not the product topology on evaluations. A path of duration `T` is
extended constantly after `T`. Every discrete path map below is measurable
because its domain is countable. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace CriticalFK.F05

abbrev BridgePath := GMCTilings.CadlagPath 1

def wordSum {n : ℕ} (w : Fin n → ℤ) : ℤ := ∑ i, w i

def wordPrefix {n : ℕ} (w : Fin n → ℤ) (j : ℕ) : ℤ :=
  ∑ i : Fin n, if i.val < j then w i else 0

def wordPath {n : ℕ} (a T : ℝ) (w : Fin n → ℤ) : BridgePath :=
  GMCTilings.stepPath (Real.toNNReal (T / n))
    (fun j => WithLp.toLp 2 (fun _ : Fin 1 => (wordPrefix w j : ℝ) / a))

lemma measurable_wordPath (n : ℕ) (a T : ℝ) :
    Measurable (wordPath (n := n) a T) := measurable_of_countable _

def wordMeasure (p : PMF ℤ) (n : ℕ) : Measure (Fin n → ℤ) :=
  Measure.pi (fun _ : Fin n => p.toMeasure)

/-- Zero when the endpoint event has zero mass. The LLT must prove that this
does not occur eventually for the endpoint sequences in the bridge theorem. -/
def discreteBridgeLaw (p : PMF ℤ) (n : ℕ) (a T : ℝ) (k : ℤ) : Measure BridgePath :=
  let μ := wordMeasure p n
  let A := {w | wordSum w = k}
  ((μ A)⁻¹ • μ.restrict A).map (wordPath a T)

def bridgeEval (t : ℝ≥0) (w : BridgePath) : ℝ := w t 0

/-- The finite-dimensional density of the centered Cauchy bridge over duration
`T`, with unconditioned terminal Cauchy scale `s`, from 0 to `x`.
The extra density at the end is essential: endpoint pinning alone is not a
definition of a bridge. The times in this predicate are strictly interior. -/
def IsCauchyBridge (μ : Measure BridgePath) (s T x : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
  (∀ᵐ w ∂μ, bridgeEval 0 w = 0 ∧ ∀ t : ℝ≥0, T ≤ t → bridgeEval t w = x) ∧
  ∀ (r : ℕ) (τ : Fin (r + 1) → ℝ≥0), StrictMono τ →
    0 < (τ 0 : ℝ) → (τ (Fin.last r) : ℝ) < T →
    ∀ F : (Fin (r + 1) → ℝ) → ℝ, Continuous F → Bornology.IsBounded (Set.range F) →
    (∫ w, F (fun i => bridgeEval (τ i) w) ∂μ) =
      ∫ y : Fin (r + 1) → ℝ,
        F y * (cauchyDensity (s * (τ 0 : ℝ) / T) (y 0) *
          (∏ i : Fin r, cauchyDensity
            (s * ((τ i.succ : ℝ) - (τ i.castSucc : ℝ)) / T)
            (y i.succ - y i.castSucc)) *
          cauchyDensity (s * (T - (τ (Fin.last r) : ℝ)) / T) (x - y (Fin.last r)) /
          cauchyDensity s x)

/-- Weak convergence against all bounded continuous functions on J1 path space. -/
def BridgeWeakLimit (μ : ℕ → Measure BridgePath) (ν : Measure BridgePath) : Prop :=
  ∀ F : BridgePath → ℝ, Continuous F → Bornology.IsBounded (Set.range F) →
    Tendsto (fun n => ∫ w, F w ∂μ n) atTop (𝓝 (∫ w, F w ∂ν))

end CriticalFK.F05
