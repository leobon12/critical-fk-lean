import CriticalFK.P02Definitions
import CriticalFK.F11Definitions
import Mathlib.Topology.MetricSpace.Thickening

/-! S17, pp.156–157. Open-port comparisons. The metric and its length/internal
distance are P02/S02 objects. `PassageData` is an input reader of finite primal
walks, not another definition of finite maps or of S12 observations. Its raw
data carry no convergence, measurability, or probabilistic theorem. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.S17

/-- A finite chronological instruction; even a repeated port is a new occurrence. -/
structure PortInstruction (X : Type*) where
  segments : ℕ
  port : Fin (segments + 1) → Set X
  tube : Fin segments → Set X

def PortInstruction.IsOpen {X : Type*} [TopologicalSpace X]
    (p : PortInstruction X) : Prop :=
  (∀ i, _root_.IsOpen (p.port i)) ∧ ∀ i, _root_.IsOpen (p.tube i)

/-- Times include both endpoints. Zero-length chronological blocks are allowed. -/
def Follows {X : Type*} [TopologicalSpace X] (p : PortInstruction X)
    (γ : C(unitInterval, X)) : Prop :=
  ∃ t : Fin (p.segments + 1) → unitInterval, Monotone t ∧
    t 0 = 0 ∧ t (Fin.last p.segments) = 1 ∧
    (∀ i, γ (t i) ∈ p.port i) ∧
    ∀ i : Fin p.segments, ∀ s ∈ Icc (t i.castSucc) (t i.succ), γ s ∈ p.tube i

/-- One strictly positive clearance for the finite instruction, fixed first. -/
def StrictlyFollows {X : Type*} [MetricSpace X] (p : PortInstruction X)
    (γ : C(unitInterval, X)) : Prop :=
  p.IsOpen ∧ ∃ r : ℝ, 0 < r ∧
    Follows ⟨p.segments, (fun i => {x | Metric.closedBall x r ⊆ p.port i}),
      (fun i => {x | Metric.closedBall x r ⊆ p.tube i})⟩ γ

/-- Only endpoint ports and one tube; useful for the unconstrained certificate. -/
def oneTube {X : Type*} (A B V : Set X) : PortInstruction X :=
  ⟨1, ![A, B], fun _ => V⟩

/-- Existing finite-walk objects are supplied as W. `part` cuts at whole-edge
indices. The drawing of each walk is read in an ordinary planar window. -/
structure PassageData (Ω : Type*) (O : Window) (W : ℕ → Type*) where
  available : Ω → (j : ℕ) → W j → Prop
  draw : Ω → (j : ℕ) → W j → C(unitInterval, O)
  edges : Ω → (j : ℕ) → W j → ℕ
  vertex : Ω → (j : ℕ) → W j → ℕ → O
  part : (j : ℕ) → W j → ℕ → ℕ → W j
  reverse : (j : ℕ) → W j → W j
  denominator : ℕ → ℝ

def PassageData.cost {Ω O W} (E : PassageData Ω O W)
    (ω : Ω) (j : ℕ) (w : W j) : ℝ≥0∞ :=
  ENNReal.ofReal ((E.edges ω j w : ℝ) / E.denominator j)

def PassageData.PositiveUnits {Ω O W} (E : PassageData Ω O W) : Prop :=
  ∀ j, 0 < E.denominator j

def PassageData.DivergingUnits {Ω O W} (E : PassageData Ω O W) : Prop :=
  Tendsto E.denominator atTop atTop

/-- Whole-edge reader identities. These are checked when an owner's walk reader
is instantiated; no stochastic property or comparison theorem is included. -/
def PassageData.WalkLaws {Ω O W} (E : PassageData Ω O W) : Prop :=
  ∀ ω j w, E.available ω j w →
    E.vertex ω j w 0 = E.draw ω j w 0 ∧
    E.vertex ω j w (E.edges ω j w) = E.draw ω j w 1 ∧
    (∀ a b, a ≤ b → b ≤ E.edges ω j w →
      E.available ω j (E.part j w a b) ∧
      E.edges ω j (E.part j w a b) = b - a ∧
      E.draw ω j (E.part j w a b) 0 = E.vertex ω j w a ∧
      E.draw ω j (E.part j w a b) 1 = E.vertex ω j w b ∧
      range (E.draw ω j (E.part j w a b)) ⊆ range (E.draw ω j w)) ∧
    (E.available ω j (E.reverse j w) ∧
      E.edges ω j (E.reverse j w) = E.edges ω j w ∧
      E.draw ω j (E.reverse j w) 0 = E.draw ω j w 1 ∧
      E.draw ω j (E.reverse j w) 1 = E.draw ω j w 0 ∧
      range (E.draw ω j (E.reverse j w)) = range (E.draw ω j w))

/-- Upper comparison is eventual on the original extraction, with free endpoints. -/
def UpperAt {Ω O W} (E : PassageData Ω O W) (d : P02.Distance O)
    (C : ℝ≥0) (ω : Ω) : Prop :=
  ∀ γ : C(unitInterval, O), (∃ s t, γ s ≠ γ t) → P02.curveLength d γ < ∞ →
    ∀ p : PortInstruction O, StrictlyFollows p γ → ∀ ε : ℝ≥0, 0 < ε →
      ∀ᶠ j in atTop, ∃ w : W j, E.available ω j w ∧ Follows p (E.draw ω j w) ∧
        E.cost ω j w ≤ (C : ℝ≥0∞) * P02.curveLength d γ + ε

/-- Compact protection with vanishing spatial error, for a deterministic
subsequence and any retained sequence of marked subwalks. -/
def Protected {Ω O W} (E : PassageData Ω O W) (ω : Ω) (r : ℕ → ℕ)
    (w : (n : ℕ) → W (r n)) (K : Set O) (x y : O) : Prop :=
  StrictMono r ∧ IsCompact K ∧ x ∈ K ∧ y ∈ K ∧
    (∀ n, E.available ω (r n) (w n)) ∧
    Tendsto (fun n => E.draw ω (r n) (w n) 0) atTop (𝓝 x) ∧
    Tendsto (fun n => E.draw ω (r n) (w n) 1) atTop (𝓝 y) ∧
    ∀ V : Set O, IsOpen V → K ⊆ V →
      ∀ᶠ n in atTop, range (E.draw ω (r n) (w n)) ⊆ V

def LowerAt {Ω O W} (E : PassageData Ω O W) (d : P02.Distance O)
    (c : ℝ≥0) (ω : Ω) : Prop :=
  ∀ (r : ℕ → ℕ) (w : (n : ℕ) → W (r n)) (K : Set O) (x y : O),
    Protected E ω r w K x y → ∀ B : ℝ≥0,
      (∀ᶠ n in atTop, E.cost ω (r n) (w n) ≤ B) →
      (c : ℝ≥0∞) * d (x, y) ≤ liminf (fun n => E.cost ω (r n) (w n)) atTop

/-- An explicit representative law suffices: equivalence of measures preserves
these common full-measure events. Numeric prototype probabilities use μ itself. -/
def Upper {Ω O W} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : PassageData Ω O W) (d : Ω → P02.Distance O) (C : ℝ≥0) : Prop :=
  ∀ᵐ ω ∂μ, UpperAt E (d ω) C ω

def Lower {Ω O W} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : PassageData Ω O W) (d : Ω → P02.Distance O) (c : ℝ≥0) : Prop :=
  ∀ᵐ ω ∂μ, LowerAt E (d ω) c ω

/-- The offset conversion changes only denominator units, never raw edge cost. -/
def PassageData.inUnits {Ω O W} (E : PassageData Ω O W) (T : ℕ → ℝ) :
    PassageData Ω O W := { E with denominator := T }

def PassageData.subsequence {Ω O W} (E : PassageData Ω O W) (r : ℕ → ℕ) :
    PassageData Ω O (fun n => W (r n)) where
  available := fun ω n => E.available ω (r n)
  draw := fun ω n => E.draw ω (r n)
  edges := fun ω n => E.edges ω (r n)
  vertex := fun ω n => E.vertex ω (r n)
  part := fun n => E.part (r n)
  reverse := fun n => E.reverse (r n)
  denominator := E.denominator ∘ r

theorem cost_nonneg {Ω O W} (E : PassageData Ω O W) (ω : Ω) (j : ℕ) (w : W j) :
    0 ≤ E.cost ω j w := bot_le

theorem lowerAt_zero {Ω O W} (E : PassageData Ω O W) (d : P02.Distance O) (ω : Ω) :
    LowerAt E d 0 ω := by
  intro r w K x y hp B hB
  simp

theorem inUnits_edges {Ω O W} (E : PassageData Ω O W) (T : ℕ → ℝ)
    (ω : Ω) (j : ℕ) (w : W j) : (E.inUnits T).edges ω j w = E.edges ω j w := rfl

theorem oneTube_segments {X : Type*} (A B V : Set X) :
    (oneTube A B V).segments = 1 := rfl

end CriticalFK.S17
