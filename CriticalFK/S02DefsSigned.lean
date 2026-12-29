import CriticalFK.S02DefsMetric
import CriticalFK.S01DefsLocal
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-! Signed critical approximants. `withDensityᵥ` is total (zero for a
nonintegrable density); integrability is a separate obligation in L2_18.
Positive/negative variation candidates remain Measures even on bad inputs. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S02

def signedDensity {U : Window} (h : Fld U) (ε : ℝ) (z : ℂ) : ℝ :=
  (2 * Real.log (1 / ε) - quantumCircle h z ε) * ε ^ 2 *
    Real.exp (2 * quantumCircle h z ε)

/-- Localized signed measure; the cutoff K is deterministic. -/
def signedApprox {U : Window} (h : Fld U) (ε : ℝ) (K : Set ℂ) : SignedMeasure ℂ :=
  (volume.restrict K).withDensityᵥ (signedDensity h ε)

def negativeApprox {U : Window} (h : Fld U) (ε : ℝ) : Measure ℂ :=
  volume.withDensity (fun z => ENNReal.ofReal (-signedDensity h ε z))

def variationApprox {U : Window} (h : Fld U) (ε : ℝ) : Measure ℂ :=
  volume.withDensity (fun z => ENNReal.ofReal |signedDensity h ε z|)

/-- Evaluation against a fixed Borel function, with its sign retained. -/
def signedTest {U : Window} (h : Fld U) (ε : ℝ) (f : ℂ → ℝ) : ℝ :=
  ∫ z, f z * signedDensity h ε z

/-- A countable testing metric can be used after any determining family is
chosen; no simultaneous convergence over all Borel sets is encoded here. -/
def compactTestError {U : Window} (h : Fld U) (ε : ℝ) (K : Set ℂ)
    (φ : ℕ → C(ℂ, ℝ)) (μ : Measure ℂ) : ℝ≥0∞ :=
  ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) *
    min 1 (ENNReal.ofReal |signedTest h ε (K.indicator (φ n)) - ∫ z in K, φ n z ∂μ|)

/-- Fixed test functions on K separating finite measures, uniformly dense in
C(K). The extensions need only be continuous on the ambient plane. -/
def DeterminesCompact (K : Set ℂ) (φ : ℕ → C(ℂ, ℝ)) : Prop :=
  ∀ f : C(K, ℝ), ∀ ε : ℝ, 0 < ε → ∃ n, ∀ z : K, |φ n z - f z| < ε

theorem signedTest_zero {U : Window} (h : Fld U) (ε : ℝ) :
    signedTest h ε (fun _ => 0) = 0 := by simp [signedTest]

theorem signedApprox_empty {U : Window} (h : Fld U) (ε : ℝ) :
    signedApprox h ε ∅ = 0 := by
  ext E hE
  simp [signedApprox, Measure.withDensityᵥ]

theorem signedApprox_apply {U : Window} (h : Fld U) (ε : ℝ) (K E : Set ℂ)
    (hI : Integrable (signedDensity h ε) (volume.restrict K)) (hE : MeasurableSet E) :
    signedApprox h ε K E = ∫ z in E, signedDensity h ε z ∂(volume.restrict K) :=
  withDensityᵥ_apply hI hE

theorem signedTest_eq_derivativePair {U : Window} (h : Fld U) (ε : ℝ) (f : ℂ → ℝ) :
    signedTest h ε f = S01.derivativePair h ε f := by
  simp only [signedTest, signedDensity, S01.derivativePair, mul_assoc]

end CriticalFK.S02
