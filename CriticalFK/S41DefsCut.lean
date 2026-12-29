import CriticalFK.S41Defs
import MoT.Anc11Def
import MoT.Anc_3_text2Def

/-! S41, definitions 2: what a cut is.

`Cut` = a field on `ℍ` with a curve from 0 to ∞. Its pieces are the `MoT.Piece`s of the two sectors of the library:
side `.left` (sector 0, left of the curve; the curve is the RIGHT bank of its pieces) and side `.right` (sector 1; the
curve is the LEFT bank of its pieces). `sector 2 i` needs no `γ < 2`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.S41

/-! ## The record and its ordered pieces -/

/-- A surface `(ℍ,h,0,∞)` with a curve from 0 to ∞. -/
abbrev Cut : Type := HField × Curve

/-- As a chain with one bead (`MoT.Dec hWin 1`). -/
def Cut.raw (p : Cut) : RawChain (Dec hWin 1) := RawChain.single (p.1, fun _ => p.2)

/-- As a surface, modulo dilations. -/
def Cut.surface (γ : ℝ) (p : Cut) : DBead γ 1 := DBead.mk γ (p.1, fun _ => p.2)

/-- The ordered chain of surfaces on one side of the curve. -/
def Cut.side (γ : ℝ) (s : Side) (p : Cut) : Chain (Bead γ) := sector γ (sideOf s) p.raw

/-- Both ordered chains. -/
def Cut.sides (γ : ℝ) (p : Cut) : Chain (Bead γ) × Chain (Bead γ) := (p.side γ .left, p.side γ .right)

/-- `d s` lists the pieces on the side `s` (`MoT.Anc.IsCut`). -/
def IsCut (γ : ℝ) (r : RawChain (Dec hWin 1)) (d : Side → CutData) : Prop :=
  ∀ s, (d s).Of γ half (walls (sideOf s)) r

/-- Every component of the complement of the curve is a piece of exactly one side, listed once. -/
def AllPieces (r : RawChain (Dec hWin 1)) (d : Side → CutData) : Prop :=
  ∀ i l h c, r i = some (l, h, c) → ∀ U, IsComp (half \ (c 0).trace) U →
    ∃! q : Side × ℕ, ((d q.1).out q.2).isSome ∧ (d q.1).idx q.2 = i ∧ ((d q.1).piece q.2).U = U

/-! ## Lengths on both sides of every arc -/

/-- Length on the bank `s` of the chain from its start to the point at distance `x` in the piece `m`: `MoT.bankPos` in
the units of S04. -/
def chainPos (γ : ℝ) (r : RawChain HField) (s : Side) (m : ℕ) (x : ℝ) : ℝ≥0∞ :=
  (∑' j, if (r j).isSome ∧ lab r j < lab r m then len γ s (fieldAt r j) else 0) +
    bank γ (fieldAt r m) s (Ioc 0 x)

/-- Two bank points sit at the same moment of the same curve exactly when they are at the same length from the start:
`MoT.Matched`. This is "the lengths on the two sides of every arc of the curve agree". -/
def SeamMatched (γ : ℝ) (d : CutData) (s : Side) (e : CutData) (t : Side) : Prop :=
  (∀ m x, (d.out m).isSome → 0 < x → chainPos γ d.out s m x < ⊤) ∧
  (∀ m x, (e.out m).isSome → 0 < x → chainPos γ e.out t m x < ⊤) ∧
  ∀ m m' x y, (d.out m).isSome → (e.out m').isSome → 0 < x → 0 < y →
    ((d.idx m = e.idx m' ∧ (d.piece m).u s x = (e.piece m').u t y) ↔
      chainPos γ d.out s m x = chainPos γ e.out t m' y)

/-- **The cut matches**: `MoT.Anc.Matches` with the lengths and areas of S04, valid at `γ = 2`. -/
structure CutMatch (γ : ℝ) (r : RawChain (Dec hWin 1)) (d : Side → CutData) : Prop where
  /-- the curve has the same length from both sides, arc by arc -/
  seam : SeamMatched γ (d .left) .right (d .right) .left
  /-- the outer length of a piece is the ambient length -/
  outer : ∀ s m l' g, (d s).out m = some (l', g) → ∀ l h c, r ((d s).idx m) = some (l, h, c) →
    ∀ B ⊆ Ioi (0 : ℝ), MeasurableSet B →
      bank γ g s B = lenM γ h (Anc.outerImage ((d s).piece m).F s B)
  /-- contacts of the curve with the real line have no length; the ambient lengths are positive and finite -/
  contact : ∀ i l h c, r i = some (l, h, c) → lenM γ h (c 0).realTrace = 0 ∧ ∀ s, 0 < len γ s h ∧ len γ s h < ⊤
  /-- the contacts are a Lebesgue null set; without this clause a curve which ends with a stretch of the real line would be allowed,
  and the two totals of the trunk could differ -/
  null : ∀ i l h c, r i = some (l, h, c) → volume (c 0).realTrace = 0
  /-- the area of a piece is the ambient area -/
  area : ∀ s m l' g, (d s).out m = some (l', g) → ∀ l h c, r ((d s).idx m) = some (l, h, c) →
    ∀ B ⊆ H, MeasurableSet B → S41.area γ g B = S41.area γ h (localCoord ((d s).piece m).F '' B)
  /-- the curve has no area; the ambient area is positive and finite -/
  lost : ∀ i l h c, r i = some (l, h, c) →
    S41.area γ h (c 0).finiteTrace = 0 ∧ 0 < S41.area γ h univ ∧ S41.area γ h univ < ⊤
  /-- lengths have no atoms and full support, on both banks of every piece -/
  diffuse : ∀ s m l' g, (d s).out m = some (l', g) → ∀ t, diffuseSupport (Ioi 0) (bank γ g t)

/-- The full a.s. geometry of a random cut: the lists exist, they contain all components, every list matches. -/
def GoodCut (γ : ℝ) (p : Cut) : Prop :=
  p.2.Simple ∧ halfChord p.2 ∧ (∃ d, IsCut γ p.raw d) ∧
    ∀ d, IsCut γ p.raw d → AllPieces p.raw d ∧ CutMatch γ p.raw d

/-- One chosen list of the pieces on the side `s`, as labelled fields. `plainBeads γ (pieceList γ s p) = p.side γ s`. -/
def pieceList (γ : ℝ) (s : Side) (p : Cut) : RawChain HField :=
  if H : ∃ d : CutData, d.Of γ half (walls (sideOf s)) p.raw then H.choose.out else fun _ => none

/-! ## The curves -/

/-- `SLE_κ(ρ;ρ)` with `ρ = w - 2 = (κ-6)/2`, the trunk of the first cut. `-1` at `κ = 4`. -/
def trunkLaw (γ : ℝ) : Measure Curve := adjLaw (γ ^ 2) (chainWeight γ - 2) (chainWeight γ - 2)

/-- `SLE_4(-1;0)` or `SLE_4(0;-1)`: force -1 on the bank `t`, which is touched; the other bank is not touched. -/
def lineTouching (t : Side) : Measure Curve := adjLaw 4 (t.select (-1) 0) (t.select 0 (-1))

/-- The curve in the chart `z ↦ -1/z`, run backwards: again a curve from 0 to ∞. The banks are exchanged. -/
def turnCurve (c : Curve) : Curve := (c.map exchange).rev

/-- The line which touches the bank `t`, sampled from 0 (`back = false`) or from ∞ (`back = true`); in both cases it is
written as a curve from 0 to ∞. The four versions of (C2). -/
def lineLaw (back : Bool) (t : Side) : Measure Curve :=
  if back then (lineTouching t.opp).map turnCurve else lineTouching t

/-- The surface in the chart `z ↦ -1/z`: marks and banks exchanged. -/
def turnField (γ : ℝ) (h : HField) : HField := chg γ hWin (fun z => -z⁻¹) h

/-- The mirror `z ↦ -z̄`: marks fixed, banks exchanged; `MoT.Anc.flipFld`. -/
def mirrorField (h : HField) : HField := Anc.flipFld h

/-! ## Moving a mark along the boundary, marks by length -/

/-- The point of the bank `s` at length `b` from 0, as a real number of absolute value `x`. -/
def pointAt (γ : ℝ) (s : Side) (b : ℝ) (h : HField) : ℝ :=
  s.sign * sInf {x : ℝ | 0 < x ∧ ENNReal.ofReal b ≤ bank γ h s (Ioc 0 x)}

/-- Move the opening mark 0 to the point at length `b` on the bank `s`; ∞ stays. Then the bank `s` has lost `b`, the
bank `s.opp` has gained it. -/
def moveStart (γ : ℝ) (s : Side) (b : ℝ) (h : HField) : HField :=
  chg γ hWin (fun z => z + (pointAt γ s b h : ℂ)) h

/-- Move the closing mark ∞ to the point at length `b` (from 0) on the bank `s`; 0 stays. -/
def moveEnd (γ : ℝ) (s : Side) (b : ℝ) (h : HField) : HField :=
  turnField γ (moveStart γ s.opp ((len γ s h).toReal - b) (turnField γ h))

/-- **The view of `y'`** in (R). `h` is a bead with opening `s = 0`, closing `e = ∞` and a third mark `y'` at length `b` on the
left bank. New chart: `0 ↦ e`, `∞ ↦ y'`, `-1 ↦ s`; it is `z ↦ y' (1 + 1/z)`, `y' < 0`. Its left bank is the old right bank
followed by the arc from `s` to `y'`, its right bank is the arc from `e` to `y'`. -/
def viewFrom (γ b : ℝ) (h : HField) : HField :=
  chg γ hWin (fun z => (pointAt γ .left b h : ℂ) * (1 + z⁻¹)) h

/-- The line from `e` to `y'` in the chart `viewFrom`: force -1 on the right at once, force -1 on the left from `s = -1`. -/
def viewLaw : Measure Curve := chordal 4 ⟨[(-1, -1)], [(0, -1)]⟩

/-- Add a bead in front of a chain. -/
def consBead (h : HField) (r : RawChain HField) : RawChain HField
  | 0 => some (-1, h)
  | n + 1 => (r n).map fun p => (|p.1|, p.2)

/-! ## Canonical chart, state of a piece, tests -/

/-- Half of the whole boundary length lies on `[-a,a]`. -/
def medianRadius (γ : ℝ) (h : HField) : ℝ := sInf {a | 0 < a ∧ lenM γ h univ ≤ 2 * lenM γ h (Icc (-a) a)}

/-- **Canonical chart**: the dilation for which `[-1,1]` carries half of the boundary length. One field for each surface
(`Q3_chart`). -/
def canon (γ : ℝ) (h : HField) : HField := chg γ hWin (mulChart (medianRadius γ h)) h

/-- A bead as a point of the space of Lemma 4.4: field, area and boundary measure on the compactified strip, in the
canonical chart. -/
def state (γ : ℝ) (h : HField) : S04.DiskState := S04.diskState γ (chg γ quantumStrip Complex.exp (canon γ h))

/-- A continuous test of a bead and of its position along the trunk, which sees only beads whose perimeter is larger
than `cut`. A chain of finite length has finitely many of them. -/
structure BeadTest where
  fn : ℝ × S04.DiskState → ℝ
  cont : Continuous fn
  bdd : ∃ C, ∀ x, fn x ≤ C
  nonneg : ∀ x, 0 ≤ fn x
  cut : ℝ
  cut_pos : 0 < cut
  small : ∀ t d, (d.2.2 : Measure ℂ).real univ ≤ cut → fn (t, d) = 0

/-- Length of the bank `s` before the bead `m`. -/
def chainStart (γ : ℝ) (r : RawChain HField) (s : Side) (m : ℕ) : ℝ≥0∞ :=
  ∑' j, if (r j).isSome ∧ lab r j < lab r m then len γ s (fieldAt r j) else 0

/-- **Laplace functional** of a chain, positions along the bank `s`. These numbers for all tests determine the law of a
chain (`Q3_laplace_unique`). -/
def laplace (γ : ℝ) (s : Side) (g : BeadTest) (r : RawChain HField) : ℝ :=
  Real.exp (-∑' m, (r m).elim 0 fun p => g.fn ((chainStart γ r s m).toReal, state γ p.2))

/-- A window: continuous with compact support in the open half-line of lengths. -/
structure Window1 where
  fn : ℝ → ℝ
  cont : Continuous fn
  compact : HasCompactSupport fn
  inside : tsupport fn ⊆ Ioi 0
  nonneg : ∀ x, 0 ≤ fn x

/-! ## Convergence of curves through their pieces -/

/-- `F` is the chart of the piece on the side `s` which contains `z`, normalized by `|F⁻¹(z)| = 1`. There is at most one. -/
def MarkedAt (c : Curve) (z : ℂ) (s : Side) (F : SphereMap) : Prop :=
  ∃ p : Piece, IsPiece half (walls (sideOf s) fun _ => c) p ∧ p.F = F ∧ ∃ w ∈ H, ‖w‖ = 1 ∧ F (pt w) = pt z

/-- **Convergence of the pieces**: on one probability space, almost surely, for each point with rational coordinates the
marked piece at this point converges in the sense of Carathéodory (its charts converge locally uniformly). -/
def PieceConvergence (μ : ℕ → Measure Curve) (ν : Measure Curve) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → Curve) (Y : Ω → Curve),
    IsProbabilityMeasure P ∧ (∀ n, HasLawOn P (X n) (μ n)) ∧ HasLawOn P Y ν ∧
    ∀ᵐ ω ∂P, ∀ q : ℚ × ℚ, 0 < q.2 → ∃ s F, MarkedAt (Y ω) ⟨q.1, q.2⟩ s F ∧
      ∃ G : ℕ → SphereMap, (∀ᶠ n in atTop, MarkedAt (X n ω) ⟨q.1, q.2⟩ s (G n)) ∧
        TendstoLocallyUniformlyOn (fun n => localCoord (G n)) (localCoord F) atTop H

/-! ## Checks -/

theorem trunkLaw_two : trunkLaw 2 = adjLaw 4 (-1) (-1) := by norm_num [trunkLaw, chainWeight]
example : lineTouching .right = adjLaw 4 0 (-1) := rfl
example : lineTouching .left = adjLaw 4 (-1) 0 := rfl
example (t : Side) : lineLaw false t = lineTouching t := rfl
example (γ : ℝ) (p : Cut) (s : Side) : plainBeads γ (pieceList γ s p) = p.side γ s := by
  by_cases H : ∃ d : CutData, d.Of γ half (walls (sideOf s)) p.raw
  · rw [Cut.side, sector, cut, pieceList]; simp only [H, dite_true]
  · rw [Cut.side, sector, cut, pieceList]; simp only [H, dite_false]; rfl

end CriticalFK.S41
