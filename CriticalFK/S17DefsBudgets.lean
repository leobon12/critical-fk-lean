import CriticalFK.S17DefsCertificates
import CriticalFK.S15DefsShells
import CriticalFK.S14DefsKernels

/-! Passage budgets and protected local shortcut events. Shells and units are
the S15/S18 objects. All minima are infima in [0,infinity], including empty tests. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.S17

/-- A closed walk separates the protected hole from the outside of the shell.
This topological definition retains loops and repeated edge occurrences. -/
def Surrounds {O : Window} (γ : C(unitInterval, O)) (z : ℂ) (r R : ℝ) : Prop :=
  γ 0 = γ 1 ∧ 0 < r ∧ r < R ∧
    (∀ t, r < dist (γ t).1 z ∧ dist (γ t).1 z < R) ∧
    ∀ p : C(unitInterval, ℂ), dist (p 0) z < r → R < dist (p 1) z →
      ∃ s t, p s = (γ t).1

def SimpleCircuit {O : Window} (γ : C(unitInterval, O)) : Prop :=
  γ 0 = γ 1 ∧ Set.InjOn γ (Ico 0 1)

def Winds {O : Window} (g : S15.ShellGeometry) (s : S15.Shell)
    (γ : C(unitInterval, O)) : Prop :=
  Surrounds γ s.center (g.inner * s.radius) (g.outer * s.radius)

/-- Whole-edge crossings use a closed outer envelope. The endpoints may lie
slightly beyond the measured radii; exact vertex hits are never required. -/
def Traverses {O : Window} (g : S15.ShellGeometry) (s : S15.Shell)
    (γ : C(unitInterval, O)) : Prop :=
  dist (γ 0).1 s.center ≤ g.inner * s.radius ∧
    g.outer * s.radius ≤ dist (γ 1).1 s.center ∧
    ∀ t, (g.inner - g.clearance) * s.radius ≤ dist (γ t).1 s.center ∧
      dist (γ t).1 s.center ≤ (g.outer + g.clearance) * s.radius

def windingCost {Ω O W} (E : PassageData Ω O W) (ω : Ω) (j : ℕ)
    (g : S15.ShellGeometry) (s : S15.Shell) : ℝ≥0∞ :=
  ⨅ (w : W j) (_ : E.available ω j w) (_ : Winds g s (E.draw ω j w)),
    (E.edges ω j w : ℝ≥0∞)

def traversalCost {Ω O W} (E : PassageData Ω O W) (ω : Ω) (j : ℕ)
    (g : S15.ShellGeometry) (s : S15.Shell) : ℝ≥0∞ :=
  ⨅ (w : W j) (_ : E.available ω j w) (_ : Traverses g s (E.draw ω j w)),
    (E.edges ω j w : ℝ≥0∞)

/-- A fixed shell is realized first, then its radius/budget is sent to zero. -/
def SmallCircuitsAt {Ω O W} (E : PassageData Ω O W) (ω : Ω) : Prop :=
  ∀ x : O, ∀ V : Set O, IsOpen V → x ∈ V → ∀ η : ℝ, 0 < η →
    ∃ r R : ℝ, 0 < r ∧ r < R ∧ 2 * R < η ∧
      ∀ᶠ j in atTop, ∃ w : W j, E.available ω j w ∧
        SimpleCircuit (E.draw ω j w) ∧ Surrounds (E.draw ω j w) x.1 r R ∧
        range (E.draw ω j w) ⊆ V ∧ E.cost ω j w < ENNReal.ofReal η

def UpperShell {Ω O W} (E : PassageData Ω O W) (ω : Ω)
    (g : S15.ShellGeometry) (s : S15.Shell) (K ξ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
    ∃ w : W j, E.available ω j w ∧ SimpleCircuit (E.draw ω j w) ∧
      Winds g s (E.draw ω j w) ∧
      E.cost ω j w ≤ ENNReal.ofReal (K * S18.weight ξ s.label + ε)

def LowerShell {Ω O W} (E : PassageData Ω O W) (ω : Ω)
    (g : S15.ShellGeometry) (s : S15.Shell) (k ξ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ w : W j,
    E.available ω j w → Traverses g s (E.draw ω j w) →
      ENNReal.ofReal (k * S18.weight ξ s.label - ε) ≤ E.cost ω j w

/-- Oriented half-square. Fixed positive width prevents the false shrinking-width
uniform-separation assertion; four directions resolve face-exit ties in order. -/
structure HalfRectangle where
  center : ℂ
  width : ℝ
  direction : Fin 4

def HalfRectangle.along (R : HalfRectangle) (z : ℂ) : ℝ :=
  if R.direction = 0 then (z - R.center).re else
  if R.direction = 1 then -(z - R.center).re else
  if R.direction = 2 then (z - R.center).im else -(z - R.center).im

def HalfRectangle.across (R : HalfRectangle) (z : ℂ) : ℝ :=
  if R.direction < 2 then (z - R.center).im else (z - R.center).re

def HalfRectangle.carrier (R : HalfRectangle) : Set ℂ :=
  {z | 0 ≤ R.along z ∧ R.along z ≤ R.width ∧ |R.across z| ≤ R.width}

def HalfRectangle.face (R : HalfRectangle) (b : Bool) : Set ℂ :=
  {z ∈ R.carrier | R.along z = if b then R.width else 0}

/-- The compact middle band, ambient annular buffer, and clearance are inputs,
owned geometrically by S15. Only the rectangle test is S17-owned. -/
def PermittedRectangle {O : Window} (M U : Set O) (d δ : ℝ)
    (R : HalfRectangle) : Prop :=
  R.width = d ∧ 0 < d ∧ 0 < δ ∧
    (∃ x ∈ M, x.1 = R.center) ∧
    ∀ z ∈ R.carrier, Metric.closedBall z δ ⊆ Subtype.val '' U

def RectangleShortcut {Ω O W} (E : PassageData Ω O W) (ω : Ω)
    (D : P02.Distance O) (M U : Set O) (d δ : ℝ) (c₁ : ℝ≥0) : Prop :=
  ∃ (R : HalfRectangle) (x y : O) (t : ℝ≥0),
    PermittedRectangle M U d δ R ∧ x.1 ∈ R.face false ∧ y.1 ∈ R.face true ∧
    ProtectedCertificate E ω (Subtype.val ⁻¹' R.carrier) x y t ∧
    (t : ℝ≥0∞) ≤ (c₁ : ℝ≥0∞) * P02.internalDistance D U x y

/-- Completed-law measurability is an obligation, not an assumption on the event. -/
def ShortcutEvent {Ω O W} (E : PassageData Ω O W) (D : Ω → P02.Distance O)
    (M U : Set O) (d δ : ℝ) (c₁ : ℝ≥0) : Set Ω :=
  {ω | RectangleShortcut E ω (D ω) M U d δ c₁}

theorem windingCost_empty {Ω O W} (E : PassageData Ω O W) (ω : Ω)
    (j : ℕ) (g : S15.ShellGeometry) (s : S15.Shell)
    (h : ∀ w, ¬ E.available ω j w) : windingCost E ω j g s = ∞ := by
  simp [windingCost, h]

theorem traversalCost_le {Ω O W} (E : PassageData Ω O W) (ω : Ω)
    (j : ℕ) (g : S15.ShellGeometry) (s : S15.Shell) (w : W j)
    (hw : E.available ω j w) (ht : Traverses g s (E.draw ω j w)) :
    traversalCost E ω j g s ≤ (E.edges ω j w : ℝ≥0∞) := by
  exact iInf_le_of_le w (iInf_le_of_le hw (iInf_le_of_le ht le_rfl))

theorem halfRectangle_center (z : ℂ) (d : ℝ) (hd : 0 ≤ d) :
    z ∈ (HalfRectangle.mk z d 0).face false := by
  simp [HalfRectangle.face, HalfRectangle.carrier, HalfRectangle.along,
    HalfRectangle.across, hd]

end CriticalFK.S17
