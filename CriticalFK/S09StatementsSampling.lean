import CriticalFK.S09DefsMarked

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S09

/-- The total intrinsic-label selection is the SAME field length in every
actual cut with correct readings, with the units of S04; one Borel function reads it
for the sampled sphere (all its loops at once) and for the marked sphere; almost
every pair of the critical cut law has correct readings; positivity for all loops.
from: P5_9, U5_9_measurable, S04.U4_3_intrinsic_version, S04.L4_4. -/
def IntrinsicLengthCorrect : Prop :=
  (∃ L : ST2.State × ST3.Loop → ℝ, Measurable L ∧
    (∀ᵐ y ∂sphereSamplingLaw, ∀ i : ST3.Occurrence y.1.2,
      intrinsicLength y.1.1 (ST3.occurrenceLoop i) = L (y.1.1, ST3.occurrenceLoop i)) ∧
    ∀ᵐ y ∂sphereMarkedLaw, intrinsicLength y.1.1.1 y.2.1 = L (y.1.1.1, y.2.1)) ∧
  (∀ s η side p e, S08.ActualPair 2 (s, η, side) p e → ProperPair p →
    intrinsicLength s η = p.1.1) ∧
  (∀ᵐ p ∂S08.quantumPairLaw 2 S08.criticalPalmConstant, ProperPair p) ∧
  ∀ᵐ y ∂sphereSamplingLaw, ∀ i : ST3.Occurrence y.1.2,
    0 < intrinsicLength y.1.1 (ST3.occurrenceLoop i)

/-- Generic inverse counting identity, with arbitrary finite qualifying
marks. Fair side designation has mass ONE and contributes no extra two.
from: elementary finite counting/Tonelli. -/
def InverseCounting : Prop :=
  ∀ (E : Type) [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    (qualifies : E → Finset ℕ), Measurable qualifies →
    let marked := μ.bind (fun x => ∑ j ∈ qualifies x, Measure.dirac (x, j))
    (inverseCountIntensity marked (fun x => (qualifies x.1).card)).map Prod.fst =
      μ.restrict {x | (qualifies x).Nonempty}

/-- Uniform small-ball control needs weak convergence, not just diffuseness
of the varying measures. from: compactness and atomlessness. -/
def UniformSmallBalls : Prop :=
  ∀ (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ℕ → Measure Y) (ν : Measure Y), FiniteWeakly μ ν →
    (∀ z, ν {z} = 0) → ∀ ε > 0, ∃ r > 0,
      (∀ z, ν (Metric.closedBall z r) < ENNReal.ofReal ε) ∧
      ∀ᶠ n in atTop, ∀ z, μ n (Metric.closedBall z r) < ENNReal.ofReal ε

/-- U5.19b sampling, p.85: joint third-product sampling kernels are weakly
continuous; the limiting triple is distinct. Measures retain conditional iid.
from: P5_17, P2_6, T1_1. -/
def AreaTripleSampling : Prop :=
  ∀ (μ : ℕ → Measure ST3.Sphere) (ν : Measure ST3.Sphere),
    (∀ n, IsProbabilityMeasure (μ n)) → IsProbabilityMeasure ν →
    FiniteWeakly μ ν → (∀ z, ν {z} = 0) →
    FiniteWeakly (fun n => ST2.threeAreaMarks (μ n)) (ST2.threeAreaMarks ν) ∧
    ∀ᵐ p ∂ST2.threeAreaMarks ν, Function.Injective p

/-- The approximating marks themselves are moved EXACTLY, for all sufficiently
large n (early triples may coincide). This repairs the implicit adjustment.
from: disjoint chart disks and local orientation-preserving homeomorphisms. -/
def TripleAdjustment : Prop :=
  ∀ (p : ℕ → Fin 3 → ST3.Sphere) (q : Fin 3 → ST3.Sphere),
    Function.Injective q →
    (∀ i, Tendsto (fun n => p n i) atTop (𝓝 (q i))) →
    ∃ A : ℕ → ST3.Sphere ≃ₜ ST3.Sphere,
      (∀ n, ContinuousMap.Homotopic (ContinuousMap.id ST3.Sphere) ⟨A n, (A n).continuous⟩) ∧
      F06.UniformlyNear (fun n x => A n x) (fun _ x => x) ∧
      ∀ᶠ n in atTop, ∀ i, A n (p n i) = q i

/-- U5.19b, p.85. from: AreaTripleSampling, TripleAdjustment, P2_6, T1_1. -/
def U5_19b : Prop := AreaTripleSampling ∧ TripleAdjustment

/-- C5.19, p.85: the actual ordinary FK law through EVERY positive edge
count, with actual iid area marks, converges on good coupled subsequences to
the specified Pcrit sphere and independent nested CLE4. Entire flag mesh,
all full loop tours, multiplicities and both intrinsic length labels occur
in OrdinaryComparison. No conformal/distance conclusion is smuggled in.
from: P5_18, U5_19a, U5_19b, P5_9, L5_8, X_KWSphere. -/
def C5_19 : Prop :=
  GoodSubsequences finiteSphereLaw sphereSamplingLaw (fun _ x y => OrdinaryComparison x y)

end CriticalFK.S09
