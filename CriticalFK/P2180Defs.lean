import CriticalFK.P2153Defs
import CriticalFK.P1647Arcs

/-! P2180: branches out of passages (`P2153.Gap5`). `Drawn`: the common labels of two sequences of interfaces, described by limit data: long arcs (begin, end, offset) and single slots (`X`), which always have the number 0 on
the consuming side. Two pairs of interfaces with the same drawing have the same branches (`P2180Draw`); `P2153.SameCommon` reads the long arcs (`P2180Common`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2180
open I01 P1548 P2153
open P598 (nodeAt sourceOf BornAt)

/-- Begin, end and offset of a long arc, as lengths over the scale. -/
abbrev Arc := ℝ × ℝ × ℝ

def sg (σ : Bool) : ℤ := if σ then -1 else 1

/-- y over the scale tends to l. -/
def Lim (P : ℕ → ℝ) (y : ℕ → ℤ) (l : ℝ) : Prop := Tendsto (fun n => (y n : ℝ) / P n) atTop (𝓝 l)

/-- The slot number d of S is the slot number b of T. -/
def Con (S T : List (ℕ × ℕ)) (d b : ℕ) : Prop := ∃ v, (v,d) ∈ S ∧ (v,b) ∈ T

/-- **The common slots of S and T are the long arcs of A and the single slots of X.** On an arc b = c + d or b = c - d (σ). Different arcs have different offsets and different ends; a single slot is no
continuation of an arc and does not stand at its end. -/
structure Drawn (P : ℕ → ℝ) (S T : ℕ → List (ℕ × ℕ)) (σ : Bool) (A : Finset Arc) (X : Finset ℝ) : Prop where
  read : ∃ (lo hi c : Arc → ℕ → ℤ) (z : ℝ → ℕ → ℤ), (∀ a ∈ A, Lim P (lo a) a.1 ∧ Lim P (hi a) a.2.1 ∧ Lim P (c a) a.2.2) ∧ (∀ x ∈ X, Lim P (z x) x) ∧
    (∀ᶠ n in atTop, (∀ a ∈ A, 0 ≤ lo a n ∧ ∀ d : ℤ, lo a n ≤ d → d < hi a n → 0 ≤ c a n + sg σ * d) ∧ ∀ x ∈ X, 0 ≤ z x n) ∧
    ∀ᶠ n in atTop, ∀ d b : ℕ, Con (S n) (T n) d b ↔ (∃ a ∈ A, lo a n ≤ d ∧ (d : ℤ) < hi a n ∧ (b : ℤ) = c a n + sg σ * d) ∨ ∃ x ∈ X, (d : ℤ) = z x n ∧ b = 0
  one : ∀ᶠ n in atTop, ∀ d b b' : ℕ, Con (S n) (T n) d b → Con (S n) (T n) d b' → b = b'
  long : ∀ a ∈ A, a.1 < a.2.1
  offsets : ∀ a ∈ A, ∀ a' ∈ A, a.2.2 = a'.2.2 → a = a'
  ends : ∀ a ∈ A, ∀ a' ∈ A, a.2.1 = a'.2.1 → a = a'
  lone : ∀ a ∈ A, ∀ x ∈ X, a.2.2 ≠ -((sg σ : ℝ) * x) ∧ a.2.1 ≠ x

/-- An arc begins (or ends) at the place x of S with the number 0 of T. -/
def Touch (σ : Bool) (A : Finset Arc) (x : ℝ) : Prop := ∃ a ∈ A, a.1 ≤ x ∧ x ≤ a.2.1 ∧ a.2.2 + (sg σ : ℝ) * x = 0

/-- A single slot of S, at the place x, has the number 0 in T. -/
def Meets (P : ℕ → ℝ) (S T : ℕ → List (ℕ × ℕ)) (x : ℝ) : Prop := ∃ d : ℕ → ℕ, Tendsto (fun n => (d n : ℝ) / P n) atTop (𝓝 x) ∧ ∀ᶠ n in atTop, Con (S n) (T n) (d n) 0

/-- The side ℓ (0 left, 1 right) on which the active slot, at the begin of the passage or remaining cell Q, continues the side list: at the start of a caller the left one; after a jump the side of the jump;
at a mark both. A fresh cell which is not explored at all is read from its root in one list: no side. -/
def Lead (v : SurfaceInput) : Part → ℕ → Prop
  | .sweep _ .start _, ℓ => ℓ = 0
  | .rest a .start, ℓ => ℓ = 0 ∧ ∃ p, nodeAt v a = some p ∧ sourceOf p = 0
  | .sweep a (.jump i) _, ℓ | .rest a (.jump i), ℓ => ∃ (k : Fin 2) (τ : ℝ≥0), BornAt v a i k τ ∧ ℓ = k.val
  | .sweep _ (.mark _ _) _, _ | .rest _ (.mark _ _), _ => True
  | _, _ => False

/-- Passages and remaining cells. -/
def Runs : Part → Prop
  | .sweep _ _ _ | .rest _ _ => True
  | _ => False

/-- Negative jumps and arcs of rings which are no central arcs. -/
def Jumps : Part → Prop
  | .bridge _ _ | .slice _ _ _ _ => True
  | _ => False

def IsSweep : Part → Prop
  | .sweep _ _ _ => True
  | _ => False

/-- **The drawing between a passage and a piece which runs on**: long arcs, and at most the active slot, which is single exactly if it continues the other side list. -/
def RunDrawn {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (b : Block Ω) (i j : ℕ) (Q : Part) : Prop :=
  ∃ (σ : ℕ → ℕ → Bool) (A : ℕ → ℕ → Finset Arc) (X : ℕ → ℕ → Finset ℝ), ∀ k < 2, ∀ l < 2, Drawn y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) (σ k l) (A k l) (X k l) ∧
    ∀ x, x ∈ X k l ↔ ∃ ℓ < 2, ℓ ≠ l ∧ Lead b.r.1.1 Q ℓ ∧ Touch (σ k ℓ) (A k ℓ) x ∧ ¬ Touch (σ k l) (A k l) x

/-- The drawing between a passage and a jump: single slots only. -/
def JumpDrawn {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (b : Block Ω) (i j : ℕ) : Prop :=
  ∀ k < 2, ∀ l < 2, ∃ X : Finset ℝ, Drawn y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) false ∅ X

/-- The numbers of the slots of S are 1, ..., m, and perhaps 0; m over the scale tends to L. -/
def Full (P : ℕ → ℝ) (S : ℕ → List (ℕ × ℕ)) (L : ℝ) : Prop := (∀ n, (S n).Pairwise fun a b => a.2 < b.2) ∧ Tendsto (fun n => ((S n).length : ℝ) / P n) atTop (𝓝 L) ∧
  ∃ m : ℕ → ℕ, Tendsto (fun n => (m n : ℝ) / P n) atTop (𝓝 L) ∧ ∀ᶠ n in atTop, ∀ d, 0 < d → ((∃ v, (v,d) ∈ S n) ↔ d ≤ m n)

end CriticalFK.P2180
