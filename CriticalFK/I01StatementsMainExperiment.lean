import CriticalFK.I01DefsMainExperiment
import CriticalFK.I01StatementsEntropy
import CriticalFK.S20StatementsTangents

/-! The Section 11 contradiction experiment on the actual augmented balanced
FK disk. Failure is an explicit hypothesis of the contradiction branch. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.I01

/-- D10.2/L10.4 augmentation, pp.171--173,181. from: D10_2,
StoppedFreshness, S08 raw-word normalization. -/
def MainProbability : Prop := ∀ p,
  IsProbabilityMeasure (finiteBalancedLaw p)

/-- U10.3 raw comparison, p.181. from: L10_4, StoppedFreshness.
The continuation starts at the stopping time, and is independent of the disk. -/
def MainRawDomination : Prop :=
  ∃ p₀ : ℕ, ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ p ≥ p₀,
    (finiteBalancedLaw p).map (fun z => fun i : Fin (F14.segmentBudget p) =>
      z.increment i) ≤ C • S08.rawWordLaw S03.cStar S03.f S03.gTilde
        (F14.segmentBudget p)

/-- U10.3 admissibility, p.181. from: MainProbability, MainRawDomination,
finite grid counting and the explicit PersistentFailure hypothesis.
A finite prefix is removed jointly from every deterministic parameter. -/
def MainRawAdmissible : Prop :=
  ∀ (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ),
    S20.AdmissibleSequence c s → PersistentFailure c buffers s interval →
      ∃ n₀, S20.RawAdmissible c
        (mainExperiment c buffers (fun n => s (n+n₀)) (fun n => interval (n+n₀)))

/-- E10.1, p.182, actual data. from: E10_1, MainProbability.
The full finite sample is retained in the lift, including all direction coins. -/
def E10_1_actual : Prop :=
  ∀ (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ),
    S20.AdmissibleSequence c s → PersistentFailure c buffers s interval → ∀ n,
      IsProbabilityMeasure (S20.liftedLaw c (mainExperiment c buffers s interval) n) ∧
      S20.liftedLaw c (mainExperiment c buffers s interval) n =
        ((finiteBalancedLaw (s n).p).prod Measure.count).withDensity
          (S20.liftDensity (finiteBalancedLaw (s n).p)
            (S20.liftEvent c (mainExperiment c buffers s interval) n)
            (mainBad c buffers (s n) (interval n)) c.moment) ∧
      ∀ᵐ z ∂S20.liftedLaw c (mainExperiment c buffers s interval) n,
        z.1 ∈ S20.liftEvent c (mainExperiment c buffers s interval) n ∧
        ∀ i, z.2 i ∈ mainBad c buffers (s n) (interval n) z.1

/-- L10.12 extraction, pp.182--183, with no free TangentSystem record.
from: MainRawAdmissible, U10_3_scales, U10_3_liftEntropy, L10_4,
S08.L5_10, RawJointUpperMass. -/
def L10_12_extraction_actual : Prop :=
  ∀ (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ),
    S20.AdmissibleSequence c s → PersistentFailure c buffers s interval →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ)
      (μ : Measure (Fin c.moment → S20.TangentRecord)),
      StrictMono ψ ∧ IsProbabilityMeasure μ ∧
      S20.IsTypicalLimit c (mainExperiment c buffers s interval) (φ ∘ ψ) μ

/-- Countability is sufficient for these actual finite readers; no assertion
about an uncountable path-space event is used. -/
theorem mainPath_measurable : Measurable FiniteBalancedSample.path :=
  measurable_of_countable _

theorem mainBad_measurable (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : S20.LargeParameters) (i : ℕ) (t : ℤ) :
    MeasurableSet {z | t ∈ mainBad c buffers s i z} := MeasurableSet.of_discrete

end CriticalFK.I01
