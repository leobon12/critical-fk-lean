import CriticalFK.P2153Defs
import CriticalFK.P2078Steps

/-! P2178: the words of the proof of `P2153.Gap3`. **The place of a slot of a rim is named by the callers which swallow it**: a slot at depth c on the side k of the caller a at the time s is cut off by one negative child, then by a child of
this child, and so on; the cells of this chain shrink to one point (`Loc`). So the name reads only sides, births, signs, sources and closed cells of the input, and `SameChild` carries it from one input to the other.
Depths c for which every step is strict are `Deep`; they are dense, the other ones are reached by continuity. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2178
open I01 P1548 P2153
open P598 (nodeAt sideOf perimOf lifeOf signOf sourceOf kid core BornAt)

/-! ### Chains of callers in the input -/

/-- The slot number x (a length) of the whole rim of a caller, counted from its root, lies at time 0 on the side k at depth c from the tip. -/
def OnSide (p : S12.PrimaryNode) (x : ℝ) (k : Fin 2) (c : ℝ) : Prop :=
  0 < Int.fract (x / perimOf p - sourceOf p) * perimOf p ∧
    ((k = 0 ∧ Int.fract (x / perimOf p - sourceOf p) * perimOf p < sideOf p 0 0 ∧ c = Int.fract (x / perimOf p - sourceOf p) * perimOf p) ∨
     (k = 1 ∧ sideOf p 0 0 < Int.fract (x / perimOf p - sourceOf p) * perimOf p ∧ c = perimOf p - Int.fract (x / perimOf p - sourceOf p) * perimOf p))

/-- A rule which says for a child (side of the parent where it is born, its signs) whether its rim is counted in the direction of the depth of the parent. -/
abbrev Rule := Fin 2 → Bool × Bool → Bool

def Rule.at (g : Rule) (k : Fin 2) (q : S12.PrimaryNode) (e : ℝ) : ℝ := if g k (signOf q) = true then e else perimOf q - e

/-- The negative child i of a, born at T on the side k, swallows the slot which lies at depth c at the time s; e is the depth just before T. -/
def Eaten (v : SurfaceInput) (a : S12.Address) (s : ℝ≥0) (k : Fin 2) (c : ℝ) (i : ℕ) (T : ℝ≥0) (e : ℝ) : Prop :=
  ∃ p q, nodeAt v a = some p ∧ nodeAt v (kid a i) = some q ∧ BornAt v a i k T ∧ s < T ∧ q.2.1 = false ∧ (∀ u, s ≤ u → u < T → sideOf p k s - c < sideOf p k u) ∧
    sideOf p k T < sideOf p k s - c ∧ sideOf p k s - c < sideOf p k T + perimOf q ∧ e = sideOf p k T + perimOf q - (sideOf p k s - c)

/-- The slot at depth c on the side k of a at the time s goes into the child l[0], then into its child l[1], and so on. -/
def Falls (g : Rule) (v : SurfaceInput) : List ℕ → S12.Address → ℝ≥0 → Fin 2 → ℝ → Prop
  | [], _, _, _, _ => True
  | i :: l, a, s, k, c => ∃ T e q k' c', Eaten v a s k c i T e ∧ nodeAt v (kid a i) = some q ∧ OnSide q (g.at k q e) k' c' ∧ Falls g v l (kid a i) 0 k' c'

/-- The chain does not end. -/
def Deep (g : Rule) (v : SurfaceInput) (a : S12.Address) (s : ℝ≥0) (k : Fin 2) (c : ℝ) : Prop := ∀ n, ∃ l : List ℕ, l.length = n ∧ Falls g v l a s k c

/-- The place of the slot: it lies in all cells of the chain (that of a itself is left out). -/
def Loc (g : Rule) (v : SurfaceInput) (a : S12.Address) (s : ℝ≥0) (k : Fin 2) (c : ℝ) : Set ST1.Sphere := {z | ∀ i l, Falls g v (i :: l) a s k c → z ∈ core .marks v ((i :: l).foldl kid a)}

/-- The slot at depth c on the side k of a at the end of [s,t) (E is the length of the side there) lies on the ring of the positive child i, born between s and t; e is its depth just after the birth. -/
def Rises (v : SurfaceInput) (a : S12.Address) (s t : ℝ≥0) (k : Fin 2) (E c : ℝ) (i : ℕ) (e : ℝ) : Prop :=
  ∃ p q σ, nodeAt v a = some p ∧ nodeAt v (kid a i) = some q ∧ BornAt v a i k σ ∧ s < σ ∧ σ < t ∧ q.2.1 = true ∧ sideOf p k σ - perimOf q < E - c ∧
    (∀ u, σ ≤ u → u < t → E - c < sideOf p k u) ∧ e = sideOf p k σ - (E - c)

/-- The place of a created slot, read from the inner side of its ring. -/
def Fresh (g g' : Rule) (v : SurfaceInput) (a : S12.Address) (s t : ℝ≥0) (k : Fin 2) (E c : ℝ) (z : ST1.Sphere) : Prop :=
  ∃ i e q k' c', Rises v a s t k E c i e ∧ nodeAt v (kid a i) = some q ∧ OnSide q (g'.at k q e) k' c' ∧ Deep g v (kid a i) 0 k' c' ∧ z ∈ Loc g v (kid a i) 0 k' c'

/-- The place of the slot x of the whole rim. -/
def Named (g : Rule) (v : SurfaceInput) (a : S12.Address) (x : ℝ) (z : ST1.Sphere) : Prop :=
  ∃ p k c, nodeAt v a = some p ∧ OnSide p x k c ∧ Deep g v a 0 k c ∧ z ∈ Loc g v a 0 k c

/-- E is the length of the side k of a just before t, L the length of what a consumes between s and t of the side which it has at s, and L' the length of what is new at the end. -/
def Spent (p : S12.PrimaryNode) (k : Fin 2) (s t : ℝ≥0) (E L L' : ℝ) : Prop :=
  Tendsto (sideOf p k) (𝓝[<] t) (𝓝 E) ∧ IsGLB (sideOf p k '' Ico s t) (sideOf p k s - L) ∧ IsGLB (sideOf p k '' Ico s t) (E - L')

/-! ### Slots of the finite maps -/
section Finite
variable {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (ω : Ω)

/-- The placed edge with the label ℓ. -/
def trace (j ℓ : ℕ) : Set ST1.Sphere :=
  gaugePlacement .marks y ω j '' ⋃ s : S03.TutteSide (ST1.representative (y.primary.finite j ω).2.1.1.1), ⋃ _ : sideNumber s = ℓ, tutteSideTrace _ s

def sideName (k : Fin 2) : F14.Side := if k = 0 then .left else .right

/-- After N steps of the caller a the slot number n of the side k, from the tip, has the label ℓ. -/
def SlotAt (j : ℕ) (a : S12.Address) (N : ℕ) (k : Fin 2) (n ℓ : ℕ) : Prop :=
  ∃ z, requestState (y.primary.finite j ω) a N = some z ∧ (sideLabels z.frame (sideName k))[n]? = some (ℓ,n)

/-- The slot number n of the whole rim of a, from its root, has the label ℓ. -/
def RimAt (j : ℕ) (a : S12.Address) (n ℓ : ℕ) : Prop := ∃ c, finiteCaller (y.primary.finite j ω) a = some c ∧ c.disk.boundary[n]? = some ℓ

/-- Close slots have close edges. -/
def Even (S : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ n m ℓ ℓ' : ℕ, S j n ℓ → S j m ℓ' → |(n : ℝ) - m| ≤ δ * y.primary.scale j → ∀ w ∈ trace y ω j ℓ, ∀ w' ∈ trace y ω j ℓ', dist w w' < ε

/-- The sequence n of numbers of slots tends to the length c. -/
def Goes (n : ℕ → ℕ) (c : ℝ) : Prop := Tendsto (fun j => (n j : ℝ) / y.primary.scale j) atTop (𝓝 c)

/-- The interface F has the length L, and at depths below L it consists of the slots S; the slot number 0 may be missing. -/
def Shown (F : ℕ → List (ℕ × ℕ)) (S : ℕ → ℕ → ℕ → Prop) (L : ℝ) : Prop :=
  Tendsto (fun j => ((F j).length : ℝ) / y.primary.scale j) atTop (𝓝 L) ∧ ∀ ψ < L, ∀ᶠ j in atTop, ∀ n ℓ : ℕ, (n : ℝ) ≤ ψ * y.primary.scale j →
    ((ℓ,n) ∈ F j → S j n ℓ) ∧ (0 < n → S j n ℓ → (ℓ,n) ∈ F j)

/-- Limit of the part of an interface between two depths. -/
def Show (F : ℕ → List (ℕ × ℕ)) (φ ψ : ℝ) : Set ST1.Sphere :=
  spatialUpperLimit fun j => ⋃ a ∈ {a | a ∈ F j ∧ φ * y.primary.scale j ≤ a.2 ∧ (a.2 : ℝ) ≤ ψ * y.primary.scale j}, trace y ω j a.1

end Finite

theorem rim_part {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (b : Block Ω) (q : BoundaryPort) (φ ψ : ℝ) : b.rim y q φ ψ = Show y b.ω (b.face y q) φ ψ := by
  unfold Block.rim Show trace Block.edges
  simp only [image_iUnion]

/-- Φ holds for almost every sample of every surface. -/
def OnSamples (Φ : ∀ {Ω : Type} [MeasurableSpace Ω], RawSurfaceData Ω → Ω → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (y : RawSurfaceData Ω), IsSurface .free y → ∀ᵐ ω ∂y.primary.law, Φ y ω

end CriticalFK.P2178
