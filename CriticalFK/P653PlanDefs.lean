import CriticalFK.P653OneCell
import CriticalFK.P653SmallBall
import CriticalFK.P653Rim

/-! Interfaces for the independent remaining parts of P653. All histories below contain
only the strict ancestors of one address. Windows are in the coordinates of the current disk. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P653
open S07 S48

abbrev Window := ℝ × ℝ

def ValidWindow (w : Window) : Prop := 0 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 1

def windowLaw (w : Window) : Measure ℝ :=
  (volume (Ioo w.1 w.2))⁻¹ • volume.restrict (Ioo w.1 w.2)

def windowCost (p : ℝ) (w : Window) : ℝ≥0∞ := ∫⁻ θ, tau p θ ∂windowLaw w

def AtEnd (w : Window) : Prop := w.2 ≤ 1 / 8 ∨ 1 - 1 / 8 ≤ w.1

/-- A sufficient condition that this negative jump misses the entire old window. -/
def Escapes (w : Window) (v : CornerPath) (n : ℕ) : Prop :=
  match jumpEnumeration v n with
  | none => False
  | some j =>
    sideJump v j.2 j.1 < 0 ∧ match j.2 with
      | .left => sidePath v .left 0 - sidePath v .left j.1 ≤ w.1
      | .right => w.2 ≤ sidePath v .left 0 + sidePath v .right j.1

def escapePower (p : ℝ) (w : Window) (v : CornerPath) : ℝ≥0∞ :=
  ∑' n, if Escapes w v n then ENNReal.ofReal (jumpSize v n ^ p) else 0

/-- Positive whole-window cost and a uniform cost outside the two endpoint classes. -/
def InteriorCost (p : ℝ) (η : ℝ≥0∞) : Prop :=
  0 < windowCost p (0, 1) ∧ windowCost p (0, 1) < ⊤ ∧
  ∀ w, ValidWindow w → ¬ AtEnd w → η ≤ windowCost p w

def EscapeBound (p : ℝ) (ρ : ℝ≥0∞) : Prop :=
  ∀ w, ValidWindow w → AtEnd w →
    ρ ≤ ∫⁻ θ, ∫⁻ v, escapePower p w v ∂cornerLaw (θ, 1 - θ) ∂windowLaw w

abbrev Ancestor (a : List ℕ) := {b : List ℕ // b <+: a ∧ b ≠ a}
abbrev History (a : List ℕ) := Ancestor a → CornerPath

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

def history (Φ : FanSpace T Z) (a : List ℕ) (z : Z) : History a :=
  fun b => Φ.path z b.1

def ownWindow (Φ : FanSpace T Z) (z : Z) (a : List ℕ) : Window :=
  ((Φ.rim z a).own (Φ.rim z a).lo, (Φ.rim z a).own (Φ.rim z a).hi)

/-- A disk is independent of the paths above it and of all the target/source numbers. -/
def DiskLaw : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [MeasurableSpace Z]
    (T : TreeSpace Ω) (Φ : FanSpace T Z), IsFan Φ → ∀ a : List ℕ,
    Φ.law.map (fun z => ((history Φ a z, Φ.marks z), T.disk (Φ.node z a))) =
      (Φ.law.map fun z => (history Φ a z, Φ.marks z)).prod unitLaw

/-- Given the strict ancestral paths, the next target is uniform in the current window. -/
def TargetLaw : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [MeasurableSpace Z]
    (T : TreeSpace Ω) (Φ : FanSpace T Z), IsFan Φ → ∀ a : List ℕ,
    (∀ᵐ z ∂Φ.law, ValidWindow (ownWindow Φ z a)) ∧
    ∀ F : History a × ℝ → ℝ≥0∞, Measurable F →
      (∫⁻ z, F (history Φ a z, sidePath (Φ.path z a) .left 0) ∂Φ.law) =
        ∫⁻ z, ∫⁻ θ, F (history Φ a z, θ) ∂windowLaw (ownWindow Φ z a) ∂Φ.law

/-- The corresponding one-cell path law; no disk sample space is assumed standard Borel. -/
def PathLaw : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [MeasurableSpace Z]
    (T : TreeSpace Ω) (Φ : FanSpace T Z), IsFan Φ → ∀ a : List ℕ,
    (∀ᵐ z ∂Φ.law, ValidWindow (ownWindow Φ z a)) ∧
    ∀ F : History a × CornerPath → ℝ≥0∞, Measurable F →
      (∫⁻ z, F (history Φ a z, Φ.path z a) ∂Φ.law) =
        ∫⁻ z, ∫⁻ θ, ∫⁻ v, F (history Φ a z, v)
          ∂cornerLaw (θ, 1 - θ) ∂windowLaw (ownWindow Φ z a) ∂Φ.law

def mass (p : ℝ) (Φ : FanSpace T Z) (a b : List ℕ) (z : Z) : ℝ≥0∞ :=
  if Negative Φ z a b then ENNReal.ofReal (Φ.sizeFrom z a b ^ p) else 0

def weightedMass (p : ℝ) (Φ : FanSpace T Z) (a b : List ℕ)
    (g : LoopDisk → ℝ≥0∞) (z : Z) : ℝ≥0∞ :=
  mass p Φ a b z * g (T.disk (Φ.node z (a ++ b)))

def generationMass (p : ℝ) (Φ : FanSpace T Z) (a : List ℕ) (d : ℕ) : ℝ≥0∞ :=
  ∑' b : {b : List ℕ // b.length = d}, ∫⁻ z, mass p Φ a b.1 z ∂Φ.law

/-- `t` is the occupation cost, `f` the mass of fresh cells, `e` the endpoint mass,
and `i` the other mass. These inequalities have no subtraction of infinite values. -/
def Budget (c η ρ τ : ℝ≥0∞) (m t f e i : ℕ → ℝ≥0∞) : Prop :=
  m 0 = 1 ∧ ∀ d,
    m (d + 1) + c * t d ≤ m d ∧
    m d = e d + i d ∧
    η * i d ≤ t d ∧
    ρ * e d ≤ f (d + 1) ∧
    τ * f d ≤ t d

end CriticalFK.P653
