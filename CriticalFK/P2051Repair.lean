import CriticalFK.P1856Defs

/-! P2051: corrected text of `P1856.Scene.flag` and of what stands on it.
The raw block shows a terminal disk as `terminalDisk`, which is rooted at the ACTIVE slot (`MosaicPiece.terminalCell`). `MosaicPiece.sides` lists the darts of
`z.disk`, which is rooted at the slot 0 of the last step. The two fillings are different classes of rooted maps, and the numbers of their darts come from
two independent choices of a representative (`ST1.representative x = x.out`). So the side number n of a terminal piece was not a place in the raw block.
Word for word the texts of `P1856Defs`, with `rawSides` for `MosaicPiece.sides`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2051
open I01 P1856

/-- Sides of a piece in the order of the RAW BLOCK. -/
def rawSides {x : PalmSample} (p : MosaicPiece x) : List (S03.TutteSide (ST1.representative x.2.1.1.1)) :=
  match p.request with
  | .terminal _ _ => (p.terminalCell.map (·.sides)).getD []
  | _ => p.sides

/-- What the raw block shows of a terminal piece ... -/
theorem block_reads {x : PalmSample} (p : MosaicPiece x) : p.terminalDisk = p.terminalCell.map (·.filling) := rfl
/-- ... and what the old text listed. -/
theorem old_reads {x : PalmSample} (p : MosaicPiece x) {a t} (h : p.request = .terminal a t) :
    p.sides = (p.after.map (·.disk.sides)).getD [] := by simp [MosaicPiece.sides, h]
theorem raw_terminal {x : PalmSample} (p : MosaicPiece x) {a t} (h : p.request = .terminal a t) :
    rawSides p = (p.terminalCell.map (·.sides)).getD [] := by simp [rawSides, h]
/-- Only terminal pieces change. -/
theorem raw_other {x : PalmSample} (p : MosaicPiece x) (h : ∀ a t, p.request ≠ .terminal a t) : rawSides p = p.sides := by
  unfold rawSides
  split
  · next a t e => exact absurd e (h a t)
  · rfl

section scenes
variable (S S' : Scene)

/-- Corrected text of `P1856.Scene.flag`. -/
def flag (a : Spot) : Option (ST1.Flag (ST4.size S.real.sample.1)) :=
  (((S.piece a.1).bind fun p => (rawSides p)[a.2.1]?).bind crossedFlag).map fun t => if a.2.2 then S03.seam S.map t else t

def spot (a : Spot) : Set ST1.Sphere := ((flag S a).map S.tile).getD ∅

def Near (Z : Set ℂ) (a : Spot) : Prop := (spot S a ∩ pt '' Z).Nonempty

def Located (η : ℝ) (Z : Set ℂ) (Q : ℕ → ℕ → Prop) (Λ : List Entry) : Prop :=
  (∀ e ∈ Λ, ∀ b, spot S (e.1.1,e.1.2,b) ⊆ Metric.ball (rationalCenter e.2) e.2.2.2) ∧
  ∀ i n, Q i n → (∃ b, Near S Z (i,n,b)) → ∃ e ∈ Λ, e.1 = (i,n) ∧ (e.2.2.2 : ℝ) ≤ η

structure Certified (η : ℝ) (Z : Set ℂ) (Λ : List Entry) (d : Data) : Prop where
  fit : S.Fit
  data : S.data = d
  fine : S.Fine η
  covers : S.Covers Z
  located : Located S η Z (fun _ _ => True) Λ

def AlikeAt (a : Spot) : Prop :=
  (flag S a).isSome = (flag S' a).isSome ∧ ∀ c, (flag S c).isSome = (flag S' c).isSome ∧
    (flag S a = flag S c ↔ flag S' a = flag S' c) ∧
    ∀ i : Fin 3, ((flag S a).map (ST1.across S.map.1.val i) = flag S c ↔ (flag S' a).map (ST1.across S'.map.1.val i) = flag S' c)

def Few (ε : ℝ) (Z : Set ℂ) : Prop :=
  ({a | Near S Z a ∧ ¬ AlikeAt S S' a}.encard : ℝ≥0∞) ≤ ENNReal.ofReal (ε * S.real.scale)

def LooseAt (δ : ℝ) (a : Spot) : Prop := ∃ (c : Spot) (i : Fin 3) (t u : _), c.1 ≠ a.1 ∧ flag S a = some t ∧ flag S c = some u ∧
  ST1.across S.map.1.val i t = u ∧ (S.loopSize t : ℝ≥0∞) ≤ ENNReal.ofReal (δ * S.real.scale) ∧
    (S.loopSize u : ℝ≥0∞) ≤ ENNReal.ofReal (δ * S.real.scale)
end scenes

section cases
variable (C : Case)
def Forces (Z : Set ℂ) (Q : Scene → Scene → Prop) : Prop :=
  ∀ bound : ℕ, ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ η : ℝ, 0 < η ∧ ∀ᶠ j in atTop, C.stage bound j {s | s ∈ C.Protects Z ∧ ∃ (Λ : List Entry) (S' : Scene),
    Certified (C.scene j s) η Z Λ (C.scene j s).data ∧ Certified S' η Z Λ (C.scene j s).data ∧ ¬ Q (C.scene j s) S'} ≤ ε

def Window : Prop := ∀ Z₁ Z : Set ℂ, Inside Z₁ Z → ∀ ε : ℝ, 0 < ε → Forces C Z fun S S' => Few S S' ε Z₁

def Thin : Prop := ∀ Z : Set ℂ, IsCompact Z → ∀ (ε : ℝ) (bound : ℕ) (θ : ℝ≥0∞), 0 < ε → θ ≠ 0 → ∃ δ : ℝ, 0 < δ ∧
  ∀ᶠ j in atTop, C.stage bound j {s | s ∈ C.Protects Z ∧ ¬ ({a | Near (C.scene j s) Z a ∧ LooseAt (C.scene j s) δ a}.encard : ℝ≥0∞) ≤
    ENNReal.ofReal (ε * (C.scene j s).real.scale)} ≤ θ
end cases

/-- Corrected text of `P1856.Gap6`. -/
def Gap6Text : Prop := Base → ∀ C : Case, Thin C
/-- Corrected text of `P1856.Gap7`. -/
def Gap7Text : Prop := Base → (∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → ∀ᵐ ω ∂x.primary.law, RingsApart x.primary ω) → Gap6Text → ∀ C : Case, Window C
end CriticalFK.P2051
