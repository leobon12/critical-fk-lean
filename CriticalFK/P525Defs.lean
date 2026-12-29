import CriticalFK.I01StatementsTrunks
import CriticalFK.I01StatementsSpine
import CriticalFK.S02StatementsSphere
import CriticalFK.S09StatementsExactVolume
import CriticalFK.S15StatementsLocal

/-! Intermediate certificates for P525. All finite curves and interfaces below
are read in the original map, at the selected indices of the same extraction. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P525

structure Selection {Ω : Type} [MeasurableSpace Ω]
    (x : I01.SpatialData Ω) (ω : Ω) where
  index : ℕ → ℕ
  strictMono : StrictMono index
  trunk : (n : ℕ) → Fin (I01.sphereTrunks (x.finite (index n) ω)).length
  bounded : ∃ K : ℕ, ∀ n, (I01.sphereTrunks (x.finite (index n) ω))[trunk n].band ≤ K

namespace Selection
variable {Ω : Type} [MeasurableSpace Ω] {x : I01.SpatialData Ω} {ω : Ω}

def curve (s : Selection x ω) (n : ℕ) : S19.Trunk :=
  (I01.sphereTrunks (x.finite (s.index n) ω))[s.trunk n]

def sample (s : Selection x ω) (n : ℕ) : S09.FiniteSample :=
  x.unmarked ω (s.index n)

end Selection

/-- A short reference loop with its actual open inside. The finite set is an
argument, so the eventual use retains exactly jointExtraction.excluded. -/
def MetricCollars (d : ST2.SphereDistance) (E : Finset ST1.Sphere) : Prop :=
  ST2.CompletionAddsMarks d ∧
  ∀ z : ST1.Sphere, ∀ V : Set ST1.Sphere, IsOpen V → z ∈ V →
    ∀ ε > 0, ∃ O : Set ST1.Sphere, ∃ γ : C(unitInterval, ST1.Sphere),
      IsOpen O ∧ IsConnected O ∧ z ∈ O ∧ closure O ⊆ V ∧
      frontier O = range γ ∧ γ 0 = γ 1 ∧ Set.InjOn γ (Iio 1) ∧
      (∀ t, γ t ∉ E) ∧ ST2.curveLength d γ < ENNReal.ofReal ε ∧
      ∀ u ∈ O, ∀ v ∈ O, |d (u, v)| < ε

/-- A finite union of original primal edges separates a ball from the outside
of V. No simple-cycle or connected-inside conclusion is built into this test. -/
def Barrier {n : ℕ} (s : S19.FiniteSample n) (w : List (S19.FiniteDart n))
    (z : ST1.Sphere) (r : ℝ) (V : Set ST1.Sphere) : Prop :=
  S19.circuitTrace s w ⊆ V ∧
  Disjoint {y | ST1.rho z y < r} (S19.circuitTrace s w) ∧
  ∀ p : C(unitInterval, ST1.Sphere), ST1.rho z (p 0) < r → p 1 ∉ V →
    ∃ t, p t ∈ S19.circuitTrace s w

def SmallBarriers {Ω : Type} [MeasurableSpace Ω]
    (J : S19.JointExtraction Ω) (μ : Measure Ω) (b : ℕ → ℝ) : Prop :=
  ∀ᵐ ω ∂μ, ∀ z : ST1.Sphere, ∀ R : ℝ, 0 < R → R < 1 →
    ∀ ε > 0, ∃ r : ℝ, 0 < r ∧ r < R ∧ ∀ᶠ n in atTop,
      ∃ w : List (S19.FiniteDart (J.index n)),
        Barrier (J.sample n ω) w z r {y | ST1.rho z y < R} ∧
        (w.length : ℝ) ≤ ε * b (J.index n)

/-- The geometric part of a circuit certificate, before the uniform clearance
from the user's finite set is added by shrinking the ambient neighborhood. -/
def CircuitInside {n : ℕ} (s : S19.FiniteSample n)
    (w : List (S19.FiniteDart n)) (O : Set ST1.Sphere)
    (z : ST1.Sphere) (r : ℝ) (V : Set ST1.Sphere) : Prop :=
  S19.IsSimplePrimalCircuit s w ∧ IsOpen O ∧ IsConnected O ∧
  frontier O = S19.circuitTrace s w ∧
  {y | ST1.rho z y < r} ⊆ O ∧ closure O ⊆ V

end CriticalFK.P525
