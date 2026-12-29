import CriticalFK.P1247Core
import CriticalFK.P1065Defs

/-! P1247: the reversal of ONE label of the first layer, and the exterior readout of the other
system. `FlipLaw` speaks about one system with its field, `Exterior` about the other one. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1247
open S10 P801 P1018 P1065

local instance : StandardBorelSpace S10.Wall := P206.wall_standardBorel

/-- The two fields have the same values on all tests supported off the closed window. -/
def SameOff (D : Window) (K K' : PlaneField) : Prop :=
  ∀ φ : PlaneTest, Disjoint (tsupport (φ : ℂ → ℝ)) (closure (points D)) → K φ = K' φ

/-- **Reversal of one label.** Countably many pieces `n`. On `E n` a cell `(P n x, t n)` which avoids
the root, one of its children `X n x` with inner side `o n x` and closure off the pole, a real lift
`K n x` of the field with height `c n` at `P`, and height `c n + 2λ` (on `U n`) or `c n - 2λ` (off
`U n`) at the child. `F n x` is `K n x - 4λ` in the child cell. The law of the flipped field on `U n`
is the law of the field off `U n`, jointly with the child cell as a window. The marks of the child
(left or right, stored level) are NOT part of the law: they may depend on the label. -/
def FlipLaw (a : ST3.Sphere) (ρ : Measure WallSample) : Prop :=
  ∃ (E U : ℕ → Set WallSample) (K F : ℕ → WallSample → PlaneField) (V : ℕ → WallSample → Window)
    (P X : ℕ → WallSample → S10.Wall) (o : ℕ → WallSample → Side) (t : ℕ → Side) (c : ℕ → ℝ),
    (∀ n, MeasurableSet (E n) ∧ MeasurableSet (U n) ∧ Measurable (K n) ∧ Measurable (F n) ∧
      Measurable (V n)) ∧
    (∀ᵐ x ∂ρ, ∀ n, x ∈ E n →
      IsRealLift x.1 (K n x) ∧ Occurs x.2 (P n x) ∧ a ∉ (P n x).side (t n) ∧
      DirectChild x.2 (P n x) (t n) (X n x) ∧ (X n x).side (o n x) ⊆ (P n x).side (t n) ∧
      pole ∉ closure ((X n x).side (o n x)) ∧
      points (V n x) = pt ⁻¹' (X n x).side (o n x) ∧
      AngularTrace (K n x) (sideChart (P n x) (t n)) (c n) ∧
      AngularTrace (K n x) (sideChart (X n x) (o n x))
        (c n + (if x ∈ U n then 2 else -2) * heightGap) ∧
      ∀ φ : PlaneTest, F n x φ = K n x φ - 4 * heightGap * ∫ z in points (V n x), φ z) ∧
    (∀ᵐ x ∂ρ, ∀ (Q Y : S10.Wall) (s u : Side), Occurs x.2 Q → a ∉ Q.side s →
      DirectChild x.2 Q s Y → Y.side u ⊆ Q.side s → pole ∉ closure (Y.side u) →
      ∃ n, x ∈ E n ∧ t n = s ∧ P n x = Q ∧ X n x = Y ∧ o n x = u) ∧
    ∀ n, (ρ.restrict (E n ∩ U n)).map (fun x => (F n x, V n x)) =
      (ρ.restrict (E n \ U n)).map (fun x => (K n x, V n x))

/-- The cell `(R, r)` contains the closed window; with `child` one of its children does. -/
def Holds (T : WallSystem) (R : S10.Wall) (r : Side) (D : Window) (child : Bool) : Prop :=
  if child then ∃ Z u, DirectChild T R r Z ∧ Z.side u ⊆ R.side r ∧
      pt '' closure (points D) ⊆ Z.side u
  else pt '' closure (points D) ⊆ R.side r

/-- **Exterior readout.** Countably many choices `R n x` of a cell of the second system which avoids
its root. For a bounded stable window `D`, the conditional probability, given the field, that the
cell (or one of its children) contains the closure of `D` and that the cell has height `e` in the
lift `K` depends only on the values of `K` off the closure of `D`. The event is a measurable set `M`
of pairs (lift, system). -/
def Exterior (b : ST3.Sphere) (σ : Measure WallSample) [IsFiniteMeasure σ] : Prop :=
  ∀ r : Side, ∃ (G : ℕ → Set WallSample) (R : ℕ → WallSample → S10.Wall),
    (∀ᵐ x ∂σ, ∀ n, x ∈ G n → Occurs x.2 (R n x) ∧ b ∉ (R n x).side r) ∧
    (∀ᵐ x ∂σ, ∀ V : S10.Wall, Occurs x.2 V → b ∉ V.side r → ∃ n, x ∈ G n ∧ R n x = V) ∧
    ∀ (n : ℕ) (D : Window), StableWindow D → Bornology.IsBounded (points D) →
      ∀ (e : ℝ) (child : Bool), ∃ (M : Set (PlaneField × WallSystem)) (w : PlaneField → ℝ≥0∞),
        MeasurableSet M ∧ Measurable w ∧
        (∀ᵐ x ∂σ, ∀ K, IsRealLift x.1 K → ((K, x.2) ∈ M ↔
          x ∈ G n ∧ AngularTrace K (sideChart (R n x) r) e ∧ Holds x.2 (R n x) r D child)) ∧
        (∀ᵐ J ∂auxiliaryLaw, ∀ K, IsRealLift J K → σ.condKernel J {T | (K, T) ∈ M} = w K) ∧
        ∀ K K', SameOff D K K' → w K = w K'

/-- A child `(X, o)` of a cell of the first system, with closure in a cell `(R, r)` of the second
one, one step apart; the heights `c`, `e`, `f` of `P`, `R`, `X` are read in one lift `m`. -/
structure Pocket (a b : ST3.Sphere) (y : AuxiliaryField × (WallSystem × WallSystem))
    (m : PlaneField) (P R X : S10.Wall) (t r o : Side) (c e f : ℝ) : Prop where
  base : Occurs y.2.1 P
  other : Occurs y.2.2 R
  avoidsA : a ∉ P.side t
  avoidsB : b ∉ R.side r
  child : DirectChild y.2.1 P t X
  inside : X.side o ⊆ P.side t
  closed : closure (X.side o) ⊆ R.side r
  off_pole : pole ∉ closure (X.side o)
  lift : IsRealLift y.1 m
  trace_base : AngularTrace m (sideChart P t) c
  trace_other : AngularTrace m (sideChart R r) e
  trace_child : AngularTrace m (sideChart X o) f
  step : |e - c| = 2 * heightGap
  child_step : |f - c| = 2 * heightGap

/-- If the child with the OTHER label is enclosed almost surely, then so is the child with this
label. -/
def Transfer (a b : ST3.Sphere) (ρ σ : Measure WallSample) [IsFiniteMeasure ρ]
    [IsFiniteMeasure σ] : Prop :=
  (∀ᵐ y ∂fullPair ρ σ, ∀ m P R X t r o c e f, Pocket a b y m P R X t r o c e f → f ≠ e →
    Enclosed y.2.2 R r (X.side o)) →
  ∀ᵐ y ∂fullPair ρ σ, ∀ m P R X t r o c e f, Pocket a b y m P R X t r o c e f →
    Enclosed y.2.2 R r (X.side o)

end CriticalFK.P1247
