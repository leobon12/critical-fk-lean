import CriticalFK.S17DefsShellTests
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Contracts for the not-yet-instantiated raw FK extraction. They are predicates
on supplied data, not fields of a purported model and not assumed theorems. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S17

/-- The elementary finite-walk cut/paste API. Concatenation retains every vertex
occurrence and each edge range. This is the property of primal walks used below. -/
def Splicing {Ω O W} (E : PassageData Ω O W) : Prop :=
  OrderedWalkLaws E ∧
  (∀ ω j u v, E.available ω j u → E.available ω j v →
    E.draw ω j u 1 = E.draw ω j v 0 → ∃ w : W j,
      E.available ω j w ∧ E.edges ω j w = E.edges ω j u + E.edges ω j v ∧
      (∀ a ≤ E.edges ω j u, E.vertex ω j w a = E.vertex ω j u a) ∧
      (∀ b ≤ E.edges ω j v,
        E.vertex ω j w (E.edges ω j u + b) = E.vertex ω j v b) ∧
      (∀ a < E.edges ω j u, range (E.draw ω j (E.part j w a (a + 1))) =
        range (E.draw ω j (E.part j u a (a + 1)))) ∧
      (∀ b < E.edges ω j v,
        range (E.draw ω j (E.part j w (E.edges ω j u + b) (E.edges ω j u + b + 1))) =
          range (E.draw ω j (E.part j v b (b + 1))))) ∧
  (∀ ω j u v, E.available ω j u → E.available ω j v →
    (range (E.draw ω j u) ∩ range (E.draw ω j v)).Nonempty →
    ∃ a b, a ≤ E.edges ω j u ∧ b ≤ E.edges ω j v ∧
      E.vertex ω j u a = E.vertex ω j v b) ∧
  (∀ ω j u (g : S15.ShellGeometry) (s : S15.Shell), E.available ω j u →
    Winds g s (E.draw ω j u) → ∃ v : W j, E.available ω j v ∧
      SimpleCircuit (E.draw ω j v) ∧ Winds g s (E.draw ω j v) ∧
      range (E.draw ω j v) ⊆ range (E.draw ω j u) ∧ E.edges ω j v ≤ E.edges ω j u)

def normalizedWinding {Ω O W} (E : PassageData Ω O W) (g : S15.ShellGeometry)
    (s : S15.Shell) (j : ℕ) (ω : Ω) : ℝ≥0∞ :=
  windingCost E ω j g s / ENNReal.ofReal (E.denominator j)

def normalizedTraversal {Ω O W} (E : PassageData Ω O W) (g : S15.ShellGeometry)
    (s : S15.Shell) (j : ℕ) (ω : Ω) : ℝ≥0∞ :=
  traversalCost E ω j g s / ENNReal.ofReal (E.denominator j)

def windingProfile {Ω O W} (E : PassageData Ω O W) (g : S15.ShellGeometry)
    (s : S15.Shell) (ω : Ω) : ℝ≥0∞ :=
  limsup (fun j => normalizedWinding E g s j ω) atTop

def traversalProfile {Ω O W} (E : PassageData Ω O W) (g : S15.ShellGeometry)
    (s : S15.Shell) (ω : Ω) : ℝ≥0∞ :=
  liminf (fun j => normalizedTraversal E g s j ω) atTop

/-- Numerical observations use one band fixed before extracting and its prescribed
open margins. These are explicit limits, not continuity of unregularized costs. -/
def BudgetConvergence {Ω O W} (E : PassageData Ω O W) (g : S15.ShellGeometry)
    (s : S15.Shell) (ω : Ω) : Prop :=
  Tendsto (fun j => normalizedWinding E g s j ω) atTop (𝓝 (windingProfile E g s ω)) ∧
  Tendsto (fun j => normalizedTraversal E g s j ω) atTop (𝓝 (traversalProfile E g s ω))

/-- Upper prototype event, with the liminf: a quantile bounds the cost at each scale separately, which (Fatou)
gives probability only to cheap circuits at infinitely many scales; a limsup would need all large scales at once. -/
def UpperPrototype {Ω O W} (E : ℤ → PassageData Ω O W)
    (g : S15.ShellGeometry) (s : S15.Shell) (K : ℝ) (i : ℤ) : Set Ω :=
  {ω | liminf (fun j => normalizedWinding (E i) g s j ω) atTop ≤ ENNReal.ofReal K}

/-- Lower prototype event, with the limsup: its failure is seen by ALL large j, so that
no convergence of the raw costs is needed. -/
def LowerPrototype {Ω O W} (E : ℤ → PassageData Ω O W)
    (g : S15.ShellGeometry) (s : S15.Shell) (k : ℝ) (i : ℤ) : Set Ω :=
  {ω | ENNReal.ofReal k ≤
    limsup (fun j => normalizedTraversal (E i) g s j ω) atTop}

/-- Eventual attainable budget of an open finite instruction. -/
def upperPortBudget {Ω O W} (E : PassageData Ω O W) (ω : Ω)
    (p : PortInstruction O) : ℝ≥0∞ :=
  limsup (fun j => ⨅ (w : W j) (_ : E.available ω j w)
    (_ : Follows p (E.draw ω j w)), E.cost ω j w) atTop

/-- Closed protected endpoint/range budget, retaining all subsequences.
An empty family has value infinity; zero-cost exceptional vertices are not added. -/
def lowerProtectedBudget {Ω O W} (E : PassageData Ω O W) (ω : Ω)
    (K : Set O) (x y : O) : ℝ≥0∞ :=
  ⨅ (r : ℕ → ℕ) (w : (n : ℕ) → W (r n)) (_ : Protected E ω r w K x y),
    liminf (fun n => E.cost ω (r n) (w n)) atTop

/-- D7.3/L7.4 closed-attainability input. A subsequential protected budget can
be realized eventually with open losses on the SAME extraction. This is much
stronger than convergence of bare path ranges or of a few minimum costs. -/
def ClosedAttainability {Ω O W} (E : PassageData Ω O W) (ω : Ω) : Prop :=
  ∀ (K : Set O) (x y : O) (t : ℝ≥0), IsCompact K → x ∈ K → y ∈ K →
    lowerProtectedBudget E ω K x y ≤ t →
    ∀ V : Set O, IsOpen V → K ⊆ V → ∀ ε η : ℝ≥0, 0 < ε → 0 < η →
      ∀ᶠ j in atTop, ∃ w : W j, E.available ω j w ∧
        dist (E.draw ω j w 0) x < ε ∧ dist (E.draw ω j w 1) y < ε ∧
        range (E.draw ω j w) ⊆ V ∧ E.cost ω j w ≤ (t : ℝ≥0∞) + η

/-- Full-data offset identity, to be supplied by L7.21/T7.17. The one carrier
contains the field, all primary/source data and the whole countable readout vector. -/
def JointUnitTransport {Ω O W} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : ℤ → PassageData Ω O W) (D : Ω → P02.Distance O) (ξ : ℝ) : Prop :=
  ∃ τ : ℤ → Ω ≃ᵐ Ω, (∀ i, μ.map (τ i) ≪ μ ∧ μ ≪ μ.map (τ i)) ∧
    (∀ i j, (E i).denominator j = (E 0).denominator j * S18.weight ξ i) ∧
    ∀ᵐ ω ∂μ, ∀ i,
      (∀ x y, D ω (x, y) =
        ENNReal.ofReal ((S18.weight ξ i)⁻¹) * D (τ i ω) (x, y)) ∧
      (∀ p, p.IsOpen → upperPortBudget (E i) ω p =
        ENNReal.ofReal ((S18.weight ξ i)⁻¹) * upperPortBudget (E 0) (τ i ω) p) ∧
      ∀ K x y, IsCompact K → lowerProtectedBudget (E i) ω K x y =
        ENNReal.ofReal ((S18.weight ξ i)⁻¹) * lowerProtectedBudget (E 0) (τ i ω) K x y

/-- A compact ordinary annular test; the external buffer strictly contains all
traversal and attachment circles. -/
def OrdinaryBand (O : Window) (g : S15.ShellGeometry) (s : S15.Shell) : Prop :=
  g.Valid ∧ 0 < s.radius ∧ g.outer + 2 * g.clearance < g.enlargement ∧
    Metric.closedBall s.center (g.enlargement * s.radius) ⊆ (O : Set ℂ)

/-- g' is a geometry whose measured band strictly contains the one of g (nested bands, p. 157). -/
def WiderBand (g g' : S15.ShellGeometry) : Prop :=
  g'.Valid ∧ g'.outer + 2 * g'.clearance < g'.enlargement ∧
    g'.inner < g.inner ∧ g.outer < g'.outer

/-- Small edges near every compact of the window (K39). -/
def LocalEdgeMesh {Ω O W} (E : PassageData Ω O W) (ω : Ω) : Prop :=
  ∀ K : Set O, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ w, E.available ω j w → ∀ a < E.edges ω j w,
    (range (E.draw ω j (E.part j w a (a + 1))) ∩ K).Nonempty → ∀ s t : unitInterval,
      dist (E.draw ω j (E.part j w a (a + 1)) s) (E.draw ω j (E.part j w a (a + 1)) t) ≤ ε

/-- Structural extraction input: metric regularity, finite-walk geometry and the P8.1 cover
theorem. The shells of the covers have a wider band than the prototype, and no convergence
of raw costs is asked (p. 159). No S17 comparison is an input. -/
def ExtractionInput {Ω O W} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : ℤ → PassageData Ω O W) (D : Ω → P02.Distance O)
    (g : S15.ShellGeometry) (s : S15.Shell) (ξ α q a b : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ Measurable D ∧ OrdinaryBand O g s ∧
    (∀ i, (E i).PositiveUnits ∧ MeasurableReader (E i) ∧ Splicing (E i)) ∧
    (∀ᵐ ω ∂μ, P02.IsLocalLengthMetric (D ω) ∧
      ∀ i, LocalEdgeMesh (E i) ω ∧ ClosedAttainability (E i) ω) ∧
    JointUnitTransport μ E D ξ ∧
    ∃ g', WiderBand g g' ∧
      ShellTransfer μ (E 0) D g' (UpperPrototype E g s) (LowerPrototype E g s) ξ α q a b

/-- Compactness of EVERY deterministic extraction, with every integer offset
retained jointly. Marginal winding/traversal laws are fixed before quantiles.
S12/S13 supply the record extraction; S14/S15 supply its common-vector cover.
These are the precise generic substitute for the unpublished full FK carrier. -/
def ScaleCompactness {Ω : Type} [MeasurableSpace Ω] (O : Window) (W : ℕ → Type)
    (ν : ℕ → Measure (ℝ≥0∞ × ℝ≥0∞)) (g : S15.ShellGeometry) (s : S15.Shell)
    (ξ α q a b : ℝ) : Prop :=
  ∀ (j : ℕ → ℕ) (T : ℕ → ℝ), StrictMono j → (∀ n, 0 < T n) →
    ∃ (r : ℕ → ℕ) (μ : Measure Ω) (E : ℤ → PassageData Ω O W)
      (D : Ω → P02.Distance O), StrictMono r ∧
      (∀ n, (E 0).denominator n = T (r n)) ∧
      ExtractionInput μ E D g s ξ α q a b ∧
      ∀ i : ℤ, ∀ᶠ n in atTop,
        μ.map (fun ω => (windingCost (E i) ω n g s, traversalCost (E i) ω n g s)) =
          ν (((j (r n) : ℤ) - i).toNat)

theorem normalizedWinding_inUnits {Ω O W} (E : PassageData Ω O W)
    (g : S15.ShellGeometry) (s : S15.Shell) (j : ℕ) (ω : Ω) :
    normalizedWinding (E.inUnits (fun _ => 1)) g s j ω = windingCost E ω j g s := by
  simp [normalizedWinding, windingCost, PassageData.inUnits]

end CriticalFK.S17
