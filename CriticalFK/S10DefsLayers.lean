import CriticalFK.S10DefsField
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Connected.Clopen

/-! S10: two-valued sets and half-layers, pp. 86, 92. No local-set theorem
is a field of a data structure. The conditional characteristic function below
tests THROUGH the closed set as well as off it, so thinness is not omitted. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S10

/-- Enumeration used only to give components stable countable names. -/
def rationalPoint (n : ℕ) : ℂ :=
  let q := (Encodable.decode (α := ℚ × ℚ) n).getD (0, 0)
  (q.1 : ℝ) + (q.2 : ℝ) * Complex.I

structure Layer where
  closed : TopologicalSpace.Closeds ℂ
  label : ℕ → ℝ

def Layer.trace (A : Layer) : Set ℂ := A.closed

/-- Hitting events of ALL open subsets of the plane. `InteractingSLE.hittingSigma` has only open subsets of the upper half-plane: it does not
see a trace below the real axis, so `ValidLayer U` could hold almost surely for no
law, and `TwoValuedCoupling` had no solution. -/
@[instance_reducible]
def planeHitting : MeasurableSpace (Set ℂ) :=
  MeasurableSpace.generateFrom {S | ∃ U : Set ℂ, IsOpen U ∧ S = {A | (A ∩ U).Nonempty}}

/-- Effros hitting sigma algebra for closed sets, and product Borel labels.
In particular we do not use the nonseparable Hausdorff metric on unbounded sets. -/
instance : MeasurableSpace Layer :=
  MeasurableSpace.comap Layer.trace planeHitting ⊔
    MeasurableSpace.comap Layer.label inferInstance

def emptyLayer : Layer := ⟨⟨∅, isClosed_empty⟩, fun _ => 0⟩
instance : Inhabited Layer := ⟨emptyLayer⟩

def rawCell (U : Window) (A : Layer) (n : ℕ) : Set ℂ :=
  connectedComponentIn (points U \ A.trace) (rationalPoint n)

def CellIndex (U : Window) (A : Layer) (n : ℕ) : Prop :=
  rationalPoint n ∈ points U \ A.trace ∧
    ∀ m < n, rationalPoint m ∉ rawCell U A n

def cell (U : Window) (A : Layer) (n : ℕ) : Window :=
  win (if CellIndex U A n then rawCell U A n else ∅)

def cellIndexAt (U : Window) (A : Layer) (z : ℂ) : ℕ :=
  if h : ∃ n, z ∈ points (cell U A n) then Nat.find h else 0

/-- The thin harmonic distribution is this function integrated against tests.
It is zero on the closed set, as required for the thin extension. -/
def layerMean (U : Window) (A : Layer) (z : ℂ) : ℝ :=
  if ∃ n, z ∈ points (cell U A n) then A.label (cellIndexAt U A z) else 0

def ValidLayer (U : Window) (A : Layer) : Prop :=
  frontier (points U) ⊆ A.trace ∧ A.trace ⊆ closure (points U) ∧
  (∀ n, CellIndex U A n → IsConnected (points (cell U A n))) ∧
  (∀ z ∈ points U \ A.trace, ∃ n, z ∈ points (cell U A n)) ∧
  (∀ n m, n ≠ m → Disjoint (points (cell U A n)) (points (cell U A m)))

/-- Full thin local-set prescription, including all boundary components.
The characteristic identity expresses the joint conditional Gaussian law for
every finite test vector, since a real linear combination is again a test.
`a,b,c` are PHYSICAL heights. -/
def TwoValuedCoupling (U : Window) (c a b : ℝ)
    (P : Measure (Fld U × Layer)) : Prop :=
  IsProbabilityMeasure P ∧ P.map Prod.fst = gffLaw U (fun _ => c) ∧
  (∀ᵐ x ∂P, ValidLayer U x.2 ∧
    volume (x.2.trace ∩ points U) = 0 ∧
    IsConnected (x.2.trace ∪ (points U)ᶜ) ∧
    ∀ n, CellIndex U x.2 n →
      x.2.label n = c - a ∨ x.2.label n = c + b) ∧
  ∀ (B : Set Layer), MeasurableSet B → ∀ φ : Test U,
    (∫ x in Prod.snd ⁻¹' B, cis (x.1 φ) ∂P) =
      ∫ x in Prod.snd ⁻¹' B,
        charGaussian (∫ z, layerMean U x.2 z * φ z)
          (greenCov (points U \ x.2.trace) φ φ) ∂P

def TwoValuedMap (U : Window) (c a b : ℝ) (F : Fld U → Layer) : Prop :=
  Measurable F ∧ TwoValuedCoupling U c a b
    ((gffLaw U (fun _ => c)).map (fun h => (h, F h)))

/-- The caller is purely conformal. This is not an S04 quantum disk. -/
def IsJordanWindow (U : Window) : Prop :=
  IGBlueprint.JordanDisk (onSphere U) ∧ Bornology.IsBounded (points U)

/-- A spherical simply connected domain in the fixed plane chart. The
coordinate pole is polar for the Dirichlet field; an exterior wall side
must not be mistaken for a simply connected punctured plane domain. A window which
does not contain the pole is bounded: in a half-plane the closed set of a layer, read
in ℂ, need not be connected with the complement. -/
def IsDirichletDomain (U : Window) : Prop :=
  ((∃ f, IsUniformization f disc (onSphere U)) ∧ Bornology.IsBounded (points U)) ∨
    ∃ f, IsUniformization f disc (onSphere U ∪ {pole})

abbrev TwoValuedFamily := (U : Window) → ℝ → ℝ → ℝ → Fld U → Layer

/-- A single Borel version for random callers. Separate arbitrary choices
for every deterministic domain would not justify the recursive sweep. Joint
measurability is expressed using restrictions from each fixed ambient window V, on the
Borel set of the U inside V: elsewhere `restrictField U` is an unspecified choice, and
nothing could be proved about it. -/
def TwoValuedFamilySpec (F : TwoValuedFamily) : Prop :=
  (∀ U : Window, IsDirichletDomain U → ∀ c a b : ℝ,
    0 < a → 0 < b → 2 * heightGap ≤ a + b → TwoValuedMap U c a b (F U c a b)) ∧
  ∀ V : Window, Measurable (fun x : Window × ℝ × ℝ × ℝ × Fld V =>
    if x.1 ≤ V then F x.1 x.2.1 x.2.2.1 x.2.2.2.1 (restrictField x.1 x.2.2.2.2)
    else emptyLayer)

/-- Total global choice. U6.1a proves the existence/correctness of this version. -/
def twoValuedFamily : TwoValuedFamily := Classical.epsilon TwoValuedFamilySpec

def twoValued (U : Window) (c a b : ℝ) : Fld U → Layer :=
  twoValuedFamily U c a b

/-- Heights after p. 92 are measured in λ units; the field remains physical. -/
def halfLayer (U : Window) (c : ℝ) : Fld U → Layer :=
  twoValued U (c * heightGap) heightGap heightGap

def fullLayer (U : Window) (c : ℝ) : Fld U → Layer :=
  twoValued U (c * heightGap) (2 * heightGap) (2 * heightGap)

/-- Selectively fill exactly the selected cells; closure includes all limit
points, not just a union of countably many closed sets. -/
def filledTrace (U : Window) (A : Layer) (F : ℕ → Layer) (s : Set ℕ) : Set ℂ :=
  closure (A.trace ∪ ⋃ n ∈ s, (F n).trace)

def selectiveFullTrace (U : Window) (c t : ℝ) (h : Fld U) : Set ℂ :=
  let A := halfLayer U c h
  filledTrace U A
    (fun n => fullLayer (cell U A n) (c + t) (restrictField (cell U A n) h))
    {n | CellIndex U A n ∧ A.label n = (c + t) * heightGap}

example : emptyLayer.trace = ∅ := rfl
example (U : Window) (c : ℝ) (h : Fld U) :
    halfLayer U c h = twoValued U (c * heightGap) heightGap heightGap h := rfl
example (U : Window) (A : Layer) (F : ℕ → Layer) :
    filledTrace U A F ∅ = A.trace := by
  simp [filledTrace, Layer.trace, A.closed.isClosed.closure_eq]
example (n : ℕ) : emptyLayer.label n = 0 := rfl

end CriticalFK.S10
