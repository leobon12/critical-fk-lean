import CriticalFK.P1548Plan
import CriticalFK.P1823Defs

/-! P2153: the notions of the plan for `P1548.Gap19` (two good charts whose blocks ask for partner families have the same block data). A `Block` is a chart with one block, a sample, marks, and the family of parts for
which the block asks. Pieces are named by their POSITION in the block; the two lists of requests have nothing else in common. What two pieces of a block have in common on their rims is read in two ways:
`Common` by the labels of the finite maps, `Overlap` by the limits of the rims, which are closed sets of the sphere. All statements are local at a place φ of the rim (a length over the scale); ends of rims are left out,
because there single labels decide. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2153
open I01 P1548
open K13 (Data IsExploration)
open P598 (Good Inside kid)

/-- A chart, a sample with marks, an input with exploration, and the parts of the block. -/
structure Block (Ω : Type) where
  ω : Ω
  r : Full
  u : MosaicMarks
  e : LocalChartType
  J : List ℕ
  π : List Part

namespace Block
variable {Ω : Type} [MeasurableSpace Ω]

/-- The list of requests. -/
def h (b : Block Ω) : ℕ := b.e.1.key.requests

/-- The chart is good and tidy, the block asks for the parts, and the finite cuts converge. -/
def Ok (y : RawSurfaceData Ω) (K : Set ℂ) (W : Window) (b : Block Ω) : Prop :=
  Good .marks y K (points W) b.e (b.ω,b.u) ∧ Tidy b.e.1 b.J ∧ ReadsAll b.r.1.1 b.h b.u b.J b.π ∧ Fits b.r b.π ∧
    ∃ C : ChartCut b.e.1, Tendsto (fun j => finiteChartCut b.e.1 (y.primary.finite j b.ω) (y.primary.scale j) b.u) atTop (𝓝 C)

/-- The piece at the position p of the block is the request i, which asks for P. -/
def Spot (b : Block Ω) (p i : ℕ) (P : Part) : Prop := b.J[p]? = some i ∧ b.π[p]? = some P

/-- Colour of the caller of the request i. -/
def blue (b : Block Ω) (i : ℕ) : Option Bool := ((mosaicRequests b.h)[i]?).map fun r => addressBlue r.address

/-- The interface q in the finite map number j: labels with their numbers. -/
def face (y : RawSurfaceData Ω) (b : Block Ω) (q : BoundaryPort) (j : ℕ) : List (ℕ × ℕ) :=
  chartInterface (y.primary.finite j b.ω) (y.primary.scale j) b.h b.u q

/-- Value of a row over the scale. -/
def level (y : RawSurfaceData Ω) (b : Block Ω) (q : SlotRowQuery) (j : ℕ) : ℝ :=
  ((slotRowValue b.e.1.key (y.primary.finite j b.ω) (y.primary.scale j) b.u q).getD 0 : ℝ) / y.primary.scale j

/-- Orientation and branches between two interfaces, as `transportRows` chooses them. -/
def turned (y : RawSurfaceData Ω) (b : Block Ω) (s t : BoundaryPort) (j : ℕ) : Bool := transportReversed (b.face y s j) (b.face y t j)
def branches (y : RawSurfaceData Ω) (b : Block Ω) (s t : BoundaryPort) (j : ℕ) : List ℤ := transportValues (b.face y s j) (b.face y t j) (b.turned y s t j)

/-- The edges of the Tutte map with the label ℓ. -/
def edges (y : RawSurfaceData Ω) (b : Block Ω) (j ℓ : ℕ) : Set (ST1.FlagSphere (ST1.representative (y.primary.finite j b.ω).2.1.1.1).1.val) :=
  ⋃ s : S03.TutteSide (ST1.representative (y.primary.finite j b.ω).2.1.1.1), ⋃ _ : sideNumber s = ℓ, tutteSideTrace _ s

/-- Limit of the part of the interface q between the lengths φ and ψ. -/
def rim (y : RawSurfaceData Ω) (b : Block Ω) (q : BoundaryPort) (φ ψ : ℝ) : Set ST1.Sphere :=
  spatialUpperLimit fun j => gaugePlacement .marks y b.ω j '' ⋃ a ∈ {a | a ∈ b.face y q j ∧ φ * y.primary.scale j ≤ a.2 ∧ (a.2 : ℝ) ≤ ψ * y.primary.scale j}, b.edges y j a.1

/-- The interface q has the length L in the limit. -/
def Reach (y : RawSurfaceData Ω) (b : Block Ω) (q : BoundaryPort) (L : ℝ) : Prop :=
  Tendsto (fun j => ((b.face y q j).length : ℝ) / y.primary.scale j) atTop (𝓝 L)

/-- **By labels**: near the place φ the slots of s are slots of t; their numbers are moved by v, or reflected at v, and v over the scale tends to o. -/
def Common (y : RawSurfaceData Ω) (b : Block Ω) (s t : BoundaryPort) (σ : Bool) (o φ : ℝ) : Prop :=
  ∃ L, b.Reach y s L ∧ ∃ α β, 0 ≤ α ∧ α < φ ∧ φ < β ∧ β < L ∧ ∃ v : ℕ → ℤ, Tendsto (fun j => (v j : ℝ) / y.primary.scale j) atTop (𝓝 o) ∧
    ∀ᶠ j in atTop, ∀ a ∈ b.face y s j, α * y.primary.scale j ≤ a.2 → (a.2 : ℝ) ≤ β * y.primary.scale j →
      ∃ c ∈ b.face y t j, c.1 = a.1 ∧ (c.2 : ℤ) - (if σ then -1 else 1) * (a.2 : ℤ) = v j

/-- **By sets**: near the place φ the rim of s is the rim of t, moved by o or reflected. -/
def Overlap (y : RawSurfaceData Ω) (b : Block Ω) (s t : BoundaryPort) (σ : Bool) (o φ : ℝ) : Prop :=
  ∃ L M, b.Reach y s L ∧ b.Reach y t M ∧ ∃ α β, 0 ≤ α ∧ α < φ ∧ φ < β ∧ β < L ∧
    if σ then 0 ≤ o - β ∧ o - α < M ∧ ∀ α' β', α ≤ α' → α' < β' → β' ≤ β → b.rim y s α' β' = b.rim y t (o - β') (o - α')
    else 0 ≤ α + o ∧ β + o < M ∧ ∀ α' β', α ≤ α' → α' < β' → β' ≤ β → b.rim y s α' β' = b.rim y t (α' + o) (β' + o)

end Block

/-! ### Sides of rings -/

/-- The innermost ring around the caller a: the longest prefix of a which is a root or a positive child. -/
def roof (v : SurfaceInput) (a : S12.Address) : S12.Address :=
  a.take (Nat.findGreatest (fun n => n = 0 ∨ a.take n = [0] ∨ P1823.SignAt v.1 (a.take n)) a.length)

/-- The ring behind whose inner side the interface k, created by the part P, lies. A slice has an outer (k = 0) and an inner side, the central ring a blue (k = 0) and a red side. -/
def Under (v : SurfaceInput) : Part → ℕ → S12.Address
  | .slice a i _ _, k => if k = 0 then roof v a else kid a i
  | .central _ _, k => if k = 0 then [] else [0]
  | .sweep a _ _, _ | .rest a _, _ | .bridge a _, _ => roof v a

/-- Q works on the side to which the interface k of P is open. -/
def Facing (v : SurfaceInput) (P : Part) (k : ℕ) (Q : Part) : Prop := ∃ a, Q.home = some a ∧ Under v P k = roof v a

/-! ### Statements -/

/-- Two sequences have the same limit, if both converge. -/
def Agree {X : Type} [TopologicalSpace X] (f g : ℕ → X) : Prop := ∀ a b, Tendsto f atTop (𝓝 a) → Tendsto g atTop (𝓝 b) → a = b

/-- Φ holds for the good blocks of one surface, for almost all inputs and marks. -/
def OnBlocks (Φ : ∀ {Ω : Type} [MeasurableSpace Ω], RawSurfaceData Ω → Block Ω → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (y : RawSurfaceData Ω), IsSurface .free y → ∀ q, IsExploration q (inputLaw y) → ∀ (K : Set ℂ) (W : Window), IsCompact K → K ⊆ points W →
    Pairs y q fun ω r => ∀ᵐ u ∂mosaicMarkLaw, ∀ e J π, Block.Ok y K W ⟨ω,r,u,e,J,π⟩ → Φ y ⟨ω,r,u,e,J,π⟩

/-- Φ holds for two good blocks over alike inputs which ask for partner families in W. -/
def OnPairs (Φ : ∀ {Ω : Type} [MeasurableSpace Ω], RawSurfaceData Ω → Block Ω → Block Ω → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (y : RawSurfaceData Ω), IsSurface .free y → ∀ q, IsExploration q (inputLaw y) → ∀ (K : Set ℂ) (U W : Window), IsCompact K → K ⊆ points W → Inside W U →
    Both y q U W fun ω r u ω' r' u' => ∀ e e' J J' π π', Block.Ok y K W ⟨ω,r,u,e,J,π⟩ → Within W r π → Block.Ok y K W ⟨ω',r',u',e',J',π'⟩ → List.Forall₂ (SamePart (points W) r r') π π' →
      Φ y ⟨ω,r,u,e,J,π⟩ ⟨ω',r',u',e',J',π'⟩

/-- All interfaces of the two blocks have the same common places. -/
def SameCommon {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (b b' : Block Ω) : Prop :=
  ∀ p i i' P P' s j j' Q Q', b.Spot p i P → b'.Spot p i' P' → b.Spot s j Q → b'.Spot s j' Q' → ∀ k < 2, ∀ l < 2, ∀ σ o φ,
    (b.Common y (i,true,k) (j,false,l) σ o φ ↔ b'.Common y (i',true,k) (j',false,l) σ o φ)

/-- The branches from the source i of the first block to j are those from i' to j' in the second: same orientation, same number, same limits. -/
def SameBranches {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (b b' : Block Ω) (i j i' j' : ℕ) : Prop :=
  ∀ k < 2, ∀ l < 2, (∀ᶠ n in atTop, b.turned y (i,true,k) (j,false,l) n = b'.turned y (i',true,k) (j',false,l) n ∧
      (b.branches y (i,true,k) (j,false,l) n).length = (b'.branches y (i',true,k) (j',false,l) n).length) ∧
    ∀ ρ : ℕ, Agree (fun n => ((((b.branches y (i,true,k) (j,false,l) n)[ρ]?).getD 0 : ℤ) : ℝ) / y.primary.scale n)
      fun n => ((((b'.branches y (i',true,k) (j',false,l) n)[ρ]?).getD 0 : ℤ) : ℝ) / y.primary.scale n

/-- Is the request i a sweep, a slice of a ring, a terminal? -/
def Block.isSweep {Ω : Type} (b : Block Ω) (i : ℕ) : Bool := (((mosaicRequests b.e.1.key.requests)[i]?).map MosaicRequest.isSweep).getD false
def Block.isChunk {Ω : Type} (b : Block Ω) (i : ℕ) : Bool := (((mosaicRequests b.e.1.key.requests)[i]?).map MosaicRequest.isChunk).getD false

end CriticalFK.P2153
