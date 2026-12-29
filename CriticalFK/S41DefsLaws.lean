import CriticalFK.S41DefsWeld
import CriticalFK.S05DefsSurfaces
import MoT.S12GDef

/-! S41, definitions 4: the exact cuts, the big chain of the first cut, moved marks, data of the auxiliary field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.S41

/-! ## The identity of a cut -/

/-- `M ⊗ μ = c ∫_0^∞ K(T) ⊗ K'(T) dT` for the pair (ordered pieces on the left, ordered pieces on the right). The tests see the
whole surfaces, in particular all lengths. -/
def CutIdentity (M : Measure HField) (μ : Measure Curve) (K K' : ℝ → Measure (RawChain HField)) : Prop :=
  AEMeasurable (Cut.sides 2) (M.prod μ) ∧ ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧
    ∀ F : Chain (Bead 2) × Chain (Bead 2) → ℝ≥0∞, Measurable F →
      ∫⁻ p, F (Cut.sides 2 p) ∂(M.prod μ) =
        c * weldInt K K' fun r r' => F (plainBeads 2 r, plainBeads 2 r')

/-- Families on the left and right of the line which touches the bank `t`: on `t` a chain of weight 1, on the other side one
disk. The curve is the right bank of the left family and the left bank of the right family. -/
def lineLeft : Side → ℝ → Measure (RawChain HField)
  | .right => diskBy 2 2 .right
  | .left => chainBy 2 1 .right
def lineRight : Side → ℝ → Measure (RawChain HField)
  | .right => chainBy 2 1 .left
  | .left => diskBy 2 2 .left

/-! ## The big chain below 4 -/

/-- The chain of weight `2w = κ-2`: its beads are ordinary disks, each with an independent trunk. -/
def disksLaw (γ : ℝ) : Measure (RawChain (Dec hWin 1)) :=
  ((chainLaw γ (2 * chainWeight γ)).prod (Measure.infinitePi fun _ : ℕ => oneCurve (trunkLaw γ))).map attach

/-- This chain up to a uniform local time. -/
def disksUpTo (γ : ℝ) : Measure (RawChain (Dec hWin 1)) :=
  ((volume.restrict (Ioi (0 : ℝ))).prod (disksLaw γ)).map fun p => upTo p.1 p.2

/-- The fields of a decorated chain. -/
def fields (r : RawChain (Dec hWin 1)) : RawChain HField := r.map Prod.fst

/-- Perimeter of the bead `n`, 0 if there is none. -/
def perim (γ : ℝ) (r : RawChain HField) (n : ℕ) : ℝ≥0∞ := (r n).elim 0 fun p => len γ .left p.2 + len γ .right p.2

/-- The number of the bead with the largest perimeter (almost surely unique). -/
def mainIdx (γ : ℝ) (r : RawChain HField) : ℕ :=
  if H : ∃ n, (r n).isSome ∧ ∀ m, perim γ r m ≤ perim γ r n then H.choose else 0

/-- The main bead with its curve. -/
def mainBead (γ : ℝ) (r : RawChain (Dec hWin 1)) : Dec hWin 1 :=
  ((r (mainIdx γ (fields r))).map Prod.snd).getD (0, fun _ => default)

/-- Total perimeter of the other beads. -/
def restLen (γ : ℝ) (r : RawChain HField) : ℝ≥0∞ := ∑' n, if n = mainIdx γ r then 0 else perim γ r n

/-- A square of pairs of lengths. -/
def square (α β : ℝ) : Set (ℝ × ℝ) := Icc α β ×ˢ Icc α β

/-! ## Order, part of a chain before and after a bead -/

def revChain (r : RawChain HField) : RawChain HField := fun n => (r n).map fun p => (-p.1, p.2)
def beforeBead (r : RawChain HField) (n : ℕ) : RawChain HField := fun m => if lab r m < lab r n then r m else none
def afterBead (r : RawChain HField) (n : ℕ) : RawChain HField := fun m => if lab r n < lab r m then r m else none

/-- A chain which its tests see completely: lengths of the beads positive, total lengths finite, different labels, the
canonical chart is a chart of the same surface, and the state carries the perimeter. -/
def Seen (γ : ℝ) (r : RawChain HField) : Prop :=
  (∀ n p, r n = some p → (∀ s, 0 < len γ s p.2) ∧ Bead.of γ (canon γ p.2) = Bead.of γ p.2 ∧
    chg γ hWin Complex.log (state γ p.2).1 = canon γ p.2 ∧
    ((state γ p.2).2.2 : Measure ℂ) univ = len γ .left p.2 + len γ .right p.2) ∧
  (∀ s, chainLen γ s r < ⊤) ∧ ∀ m n, (r m).isSome → (r n).isSome → lab r m = lab r n → m = n

/-! ## Two marks on the disk of S04 and S05 -/

/-- Möbius chart `ℍ → 𝔻` with `0 ↦ x`, `∞ ↦ y`; the positive ray is the counterclockwise arc from `x` to `y`. -/
def markMap (x y : ℂ) (z : ℂ) : ℂ :=
  let k : ℂ := Complex.I / (star x * y - 1)
  (x + k * y * z) / (1 + k * z)

/-- A disk of `S05.J` (field in the strip, root `x`, target `y`) as a field on `ℍ` with the marks 0, ∞. -/
def markedField (γ : ℝ) (d : S04.RootedState × ℂ) : HField :=
  chg γ hWin (fun z => Complex.log (S04.uncayley (markMap d.1.2 d.2 z))) d.1.1.1

/-! ## The auxiliary field ψ -/

/-- Heights `u` on the negative ray and `v` on the positive ray. -/
def heights (u v : ℝ) : Steps := ⟨fun x => if x < 0 then u else v, {0}⟩

/-- Data of ψ whose zero level line has the law `SLE_4(ρL;ρR)`: `-λ(1+ρL)` and `λ(1+ρR)`. -/
def lineData (ρL ρR : ℝ) : Steps := heights (-(lam 4 * (1 + ρL))) (lam 4 * (1 + ρR))

/-- Data of ψ in a piece, in the chart of the piece: on the outer bank as before, on the curve `-λ` (left face) or `λ`
(right face). -/
def pieceData (ρL ρR : ℝ) : Side → Steps
  | .left => heights (-(lam 4 * (1 + ρL))) (-lam 4)
  | .right => heights (lam 4) (lam 4 * (1 + ρR))

/-- ψ read in the chart of a piece; no change of the values at `κ = 4`. -/
def psiIn (p : Piece) (h : HField) : HField := pullAdd hWin (localCoord p.F) (fun _ => 0) h

/-- `K` is a law of ψ given the line `c`: in the pieces independent fields with the data `pieceData`. -/
def PieceFields (ρL ρR : ℝ) (c : Curve) (K : Measure HField) : Prop :=
  IsProbabilityMeasure K ∧
  (∀ s p, IsPiece half (walls (sideOf s) fun _ => c) p → HasLawOn K (psiIn p) (pieceData ρL ρR s).law) ∧
  ∀ (n : ℕ) (s : Fin n → Side) (p : Fin n → Piece),
    (∀ i, IsPiece half (walls (sideOf (s i)) fun _ => c) (p i)) → Function.Injective (fun i => (p i).U) →
    iIndepFun (fun i => psiIn (p i)) K

/-- The forces which occur. -/
def Force (r : ℝ) : Prop := r = 0 ∨ r = -1

/-! ## Checks -/

/-- `ofReal x` tends to a limit from both sides in `ℝ≥0∞`: distance at most `δ`. -/
def Within (x y : ℝ≥0∞) (δ : ℝ) : Prop := x ≤ y + ENNReal.ofReal δ ∧ y ≤ x + ENNReal.ofReal δ

example (x y : ℂ) : markMap x y 0 = x := by simp [markMap]
example (ρL ρR : ℝ) : (lineData ρL ρR).value (-1) = -(lam 4 * (1 + ρL)) := by simp [lineData, heights]
example : pieceData (-1) (-1) .left = heights 0 (-lam 4) := by simp [pieceData]
example (γ : ℝ) : γ ^ 2 - 2 * chainWeight γ = 2 := by unfold chainWeight; ring
/-- The new arc keeps the unit circle: for `|x| = |y| = 1` and real `z` numerator and denominator have the same size. -/
example (x y : ℂ) (hx : star x * x = 1) (hy : star y * y = 1) (hxy : star x * y ≠ 1) (t : ℝ) :
    let k : ℂ := Complex.I / (star x * y - 1)
    (x + k * y * t) * star (x + k * y * t) = (1 + k * t) * star (1 + k * t) := by
  intro k
  have h1 : star x * y - 1 ≠ 0 := sub_ne_zero.2 hxy
  have h2 : x * star y - 1 ≠ 0 := by
    intro h; apply h1; have := congrArg star h
    simpa [mul_comm] using this
  have hk : k = Complex.I / (star x * y - 1) := rfl
  have hk' : star k = -Complex.I / (x * star y - 1) := by
    rw [hk]; simp [mul_comm]
  have e1 : k * (star x * y - 1) = Complex.I := by rw [hk]; field_simp
  have e2 : star k * (x * star y - 1) = -Complex.I := by rw [hk']; field_simp
  have e3 : star (x + k * y * t) = star x + star k * star y * t := by simp
  have e4 : star (1 + k * t) = 1 + star k * t := by simp
  rw [e3, e4]
  linear_combination (1 : ℂ) * hx + (k * star k * t ^ 2) * hy + (t : ℂ) * e1 + (t : ℂ) * e2

end CriticalFK.S41
