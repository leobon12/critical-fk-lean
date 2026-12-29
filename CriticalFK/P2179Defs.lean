import CriticalFK.P2178Defs
import CriticalFK.P2036Facts

/-! P2179: the words of the proof of `P2153.Gap4`. **A slot of an interface is named by the ring on which it lies, the side of this ring, and its number there** (`Ring`). A side of a ring is named by the caller d to which it is open: `Under` for a piece which creates,
`roof` for a caller which consumes. `Follows`: between two depths the interface runs along one side of one ring, with speed one. Nothing here speaks of points of the sphere, except `ringRim`, the limit of a part of a side of a ring. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2179
open I01 P1548 P2153
open P598 (kid perimOf)
open P2178 (RimAt SlotAt trace sideName)
open P2036 (nd)

/-- The ring over g has a side which is open to the caller d. The central ring (g = []) has a blue side [] and a red side [0]; the ring of a positive child g has the inner side g and an outer side, named by the roof of the mother. -/
def Sides (v : SurfaceInput) (g d : S12.Address) : Prop :=
  (g = [] ∧ (d = [] ∨ d = [0])) ∨ (g ≠ [] ∧ g ≠ [0] ∧ P1823.SignAt v.1 g ∧ (d = g ∨ ∃ a i, g = kid a i ∧ d = roof v a))

/-- Length of this side of the ring. -/
def size (v : SurfaceInput) (g d : S12.Address) : ℝ := perimOf (nd v (if g = [] then d else g))

section Finite
variable {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (ω : Ω)

/-- ℓ is the slot number x, from the tip, of the ring which the step I of the caller a finds, just after this step; the filling of the ring is the child i of a. Number 0 (the active slot) is left out. -/
def OuterAt (j : ℕ) (a : S12.Address) (i x ℓ : ℕ) : Prop :=
  ∃ c e, ∃ I : ℕ, ∃ k : Fin 2, ∃ runs : List ℕ, finiteCaller (y.primary.finite j ω) a = some c ∧ (requestTrace (y.primary.finite j ω) a)[I]? = some e ∧
    finiteCaller (y.primary.finite j ω) (kid a i) = some (detachedCaller (y.primary.finite j ω).2.1 c e) ∧ e.step = .face (sideName k) runs ∧ 0 < x ∧ x + 1 < runs.length ∧ SlotAt y ω j a (I + 1) k x ℓ

/-- ℓ is the slot number x of the ring over g, on the side which is open to d. Inner sides are the whole rim of d, from its root. -/
def Ring (j : ℕ) (g d : S12.Address) (x ℓ : ℕ) : Prop :=
  if g = [] ∨ d = g then RimAt y ω j d x ℓ else ∃ a i, g = kid a i ∧ OuterAt y ω j a i x ℓ

/-- Limit of the part between the lengths u and w of this side of the ring. -/
def ringRim (g d : S12.Address) (u w : ℝ) : Set ST1.Sphere :=
  spatialUpperLimit fun j => ⋃ a ∈ {a : ℕ × ℕ | Ring y ω j g d a.2 a.1 ∧ u * y.primary.scale j ≤ a.2 ∧ (a.2 : ℝ) ≤ w * y.primary.scale j}, trace y ω j a.1

/-- Every slot has one label, and the two sides of a ring have no label in common. -/
structure Labels : Prop where
  one : ∀ g d, Sides (surfaceInput y ω) g d → ∀ᶠ j in atTop, ∀ x ℓ ℓ', Ring y ω j g d x ℓ → Ring y ω j g d x ℓ' → ℓ = ℓ'
  two : ∀ g d d', Sides (surfaceInput y ω) g d → Sides (surfaceInput y ω) g d' → d ≠ d' → ∀ᶠ j in atTop, ∀ x x' ℓ, Ring y ω j g d x ℓ → ¬ Ring y ω j g d' x' ℓ

/-- Rings do not touch, and a ring is a simple loop: a part of a ring lies in a part of a ring only if the rings are the same, and if it is the same side, the numbers are in the right order. -/
def Loops : Prop :=
  ∀ g d g' d', Sides (surfaceInput y ω) g d → Sides (surfaceInput y ω) g' d' → ∀ u w u' w' : ℝ, 0 < u → u < w → w < size (surfaceInput y ω) g d → 0 < u' → u' < w' → w' < size (surfaceInput y ω) g' d' →
    ringRim y ω g d u w ⊆ ringRim y ω g' d' u' w' → g = g' ∧ (d = d' → u' ≤ u ∧ w ≤ w')

end Finite

/-- First and last number on the ring of the depths between φ and ψ; the numbers are κ + θ, or κ - θ if rev. -/
def low (rev : Bool) (κ φ ψ : ℝ) : ℝ := if rev then κ - ψ else κ + φ
def high (rev : Bool) (κ φ ψ : ℝ) : ℝ := if rev then κ - φ else κ + ψ

/-- The number κ + n or κ - n. -/
def spot (rev : Bool) (κ n : ℝ) : ℝ := if rev then κ - n else κ + n

/-- **Between the depths u and w the interface q runs along the side d of the ring over g**: its slots there are slots of this side (`sound`) and no slot of the side is left out (`full`); the number on the ring is κ + depth or κ - depth. -/
structure Follows {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (b : Block Ω) (q : BoundaryPort) (g d : S12.Address) (rev : Bool) (κ u w : ℝ) : Prop where
  side : Sides (surfaceInput y b.ω) g d
  pos : 0 < low rev κ u w
  lt : high rev κ u w < size (surfaceInput y b.ω) g d
  sound : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ a ∈ b.face y q j, u * y.primary.scale j ≤ a.2 → (a.2 : ℝ) ≤ w * y.primary.scale j →
    ∃ x : ℕ, Ring y b.ω j g d x a.1 ∧ |(x : ℝ) - spot rev (κ * y.primary.scale j) a.2| ≤ ε * y.primary.scale j
  full : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : ℕ, low rev κ u w * y.primary.scale j ≤ x → (x : ℝ) ≤ high rev κ u w * y.primary.scale j →
    ∃ a ∈ b.face y q j, Ring y b.ω j g d x a.1 ∧ |(x : ℝ) - spot rev (κ * y.primary.scale j) a.2| ≤ ε * y.primary.scale j

/-- In every interval of depths of the interface q there is a smaller one where it runs along the side d of a ring. -/
def Runs {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (b : Block Ω) (q : BoundaryPort) (d : S12.Address) : Prop :=
  ∀ L, b.Reach y q L → ∀ u w, 0 ≤ u → u < w → w ≤ L → ∃ u' w' g rev κ, u < u' ∧ u' < w' ∧ w' < w ∧ Follows y b q g d rev κ u' w'

/-- One size: two common labels a, a' of s (between α and β) with numbers c, c' in t (between γ and η) which are close in both have the same distance in both, and all slots of s between them are slots of t, in the same or in the opposite order. -/
def TightAt {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (b : Block Ω) (s t : BoundaryPort) (α β γ η δ : ℝ) (j : ℕ) : Prop :=
  ∀ a ∈ b.face y s j, ∀ a' ∈ b.face y s j, ∀ c ∈ b.face y t j, ∀ c' ∈ b.face y t j,
    c.1 = a.1 → c'.1 = a'.1 → α * y.primary.scale j ≤ a.2 → a.2 < a'.2 → (a'.2 : ℝ) ≤ β * y.primary.scale j → γ * y.primary.scale j ≤ c.2 → (c.2 : ℝ) ≤ η * y.primary.scale j →
    γ * y.primary.scale j ≤ c'.2 → (c'.2 : ℝ) ≤ η * y.primary.scale j → (a'.2 : ℝ) - a.2 ≤ δ * y.primary.scale j → |(c'.2 : ℝ) - c.2| ≤ δ * y.primary.scale j →
      ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ (c'.2 : ℤ) - c.2 = τ * ((a'.2 : ℤ) - a.2) ∧ ∀ e ∈ b.face y s j, a.2 ≤ e.2 → e.2 ≤ a'.2 → ∃ f ∈ b.face y t j, f.1 = e.1 ∧ (f.2 : ℤ) - c.2 = τ * ((e.2 : ℤ) - a.2)

/-- Common labels of s and t which are close in both have only common labels between them. The windows leave out the ends of both interfaces. -/
def Tight {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (b : Block Ω) (s t : BoundaryPort) : Prop :=
  ∀ L M, b.Reach y s L → b.Reach y t M → ∀ α β γ η, 0 < α → β < L → 0 < γ → η < M → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, TightAt y b s t α β γ η δ j

/-- Close slots of the interface q have close edges, away from its end. -/
def Close {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (b : Block Ω) (q : BoundaryPort) : Prop :=
  ∀ M, b.Reach y q M → ∀ ψ < M, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ a ∈ b.face y q j, ∀ a' ∈ b.face y q j, (a.2 : ℝ) ≤ ψ * y.primary.scale j → (a'.2 : ℝ) ≤ ψ * y.primary.scale j →
    |(a.2 : ℝ) - a'.2| ≤ δ * y.primary.scale j → ∀ w ∈ trace y b.ω j a.1, ∀ w' ∈ trace y b.ω j a'.1, dist w w' < ε

end CriticalFK.P2179
