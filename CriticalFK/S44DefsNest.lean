import CriticalFK.S44DefsSigned
import CriticalFK.S41DefsLaws
import CriticalFK.S42Defs

/-! S44, definitions 5: the tree of surfaces which the level lines cut out of the critical disk (H05, section 3, table), as a function of the
pair `(φ,ψ)`: `φ` the field of the disk on `ℍ` with marks 0, ∞, `ψ` the auxiliary field. It joins the exact cuts of S41 (C1, C2), the
nested lengths `S42.Nest`, and the exploration `crit ψ`.

First the trunk; its pieces on the side `s` are the beads of level 1. In a bead one more line, which touches the trunk side only. It cuts off
ONE critical disk at the old side; the pieces at the trunk side are the beads of the next level. Heights (left of the trunk; right of it
all signs change):
  odd level:  old side 0, trunk side -λ, line 0 | -2λ, the disk has the value 0: a region without a loop, a NEGATIVE child;
  even level: old side -2λ, trunk side -λ, line -2λ | 0, the disk has the value -2λ: a filling of a loop, a POSITIVE child.
A loop is met first at the start of its bead (chart mark 0 of the disk); a disk of value 0 is cut off at the end of its bead (chart mark ∞).
Addresses as in S42: `k :: σ` is the bead number `k` inside the bead `σ`, `[]` is the whole side. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S44

/-- A surface on `ℍ` with marks 0, ∞ and the auxiliary field in the same chart. -/
abbrev Duo := HField × HField

/-- `D_2` with an independent zero-boundary field. -/
def duoLaw : Measure Duo := S41.D2.prod (gffLaw hWin (fun _ => 0))

/-- A vertex of the tree: its label in the chain (order along the trunk), the surface, and its chart in the first half-plane. -/
structure Node where
  label : ℝ
  duo : Duo
  chart : SphereMap

/-- **Canonical numbering**, `t` = bank along the trunk: by decreasing length of this bank, without gaps; the label is the length of
the bank before the piece (`S42.Canonical`). It is a function of the lengths alone. With a free choice of the numbers the choice
could look into the fields of the pieces, and "given the lengths the disks are independent" would be false. And in the canonical chart of
S41: a free dilation could depend on the fields in a way which is not measurable, and
`graphPath` commutes with each fixed dilation only almost surely. So the list is a function of surface and line. -/
def Numbered (t : Side) (d : CutData) : Prop := ∀ k, (d.out k).isSome →
  S41.medianRadius 2 (fieldAt d.out k) = 1 ∧ lab d.out k = (S41.chainStart 2 d.out t k).toReal ∧
  ∀ j < k, (d.out j).isSome ∧ S41.len 2 t (fieldAt d.out k) < S41.len 2 t (fieldAt d.out j)

/-- The list of the pieces of the surface `x` on the side `s` of the curve `c`. It is unique: numbers, labels and charts are canonical. -/
def cutList (s t : Side) (x : Duo) (c : Curve) : CutData :=
  if H : ∃ d : CutData, d.Of 2 half (walls (sideOf s)) (S41.Cut.raw (x.1, c)) ∧ Numbered t d then H.choose
  else ⟨fun _ => 0, fun _ => default, fun _ => none⟩

/-- The piece number `k` as a vertex. -/
def Node.piece (s t : Side) (c : Curve) (v : Node) (k : ℕ) : Option Node :=
  let d := cutList s t v.duo c
  (d.out k).map fun p => ⟨p.1, (p.2, S41.psiIn (d.piece k) v.duo.2), v.chart ∘ (d.piece k).F⟩

/-- Data of the line in a bead of level `n ≥ 1` on the side `s` of the trunk: `ψ ± λ` with the sign for which the line has the
heights -λ | λ and the forces 0 on the old side, -1 on the trunk side. -/
def innerField (s : Side) (n : ℕ) (ψ : HField) : HField :=
  let k := shift ψ (-(s.sign * S10.heightGap))
  if Even n then k else -k

/-- The line in a bead of level `n ≥ 1`; its law is `S41.lineTouching s.opp`. Level 0 is the trunk. -/
def nodeLine (s : Side) (n : ℕ) (ψ : HField) : Curve :=
  if n = 0 then line ψ
  else graphPath 4 (Word.adjacent (s.select 0 (-1)) (s.select (-1) 0)) (innerField s n ψ)

/-- **The beads.** Level 1: pieces of the trunk on the side `s`; afterwards the pieces of the line on the trunk side, which is
the side `s.opp` of the line. -/
def bead (s : Side) (x : Duo) : List ℕ → Option Node
  | [] => some ⟨0, x, id⟩
  | k :: σ => (bead s x σ).bind fun v =>
      v.piece (if σ = [] then s else s.opp) s.opp (nodeLine s σ.length v.duo.2) k

/-- **The disks**: in the bead `σ ≠ []` the piece of its line on the old side (almost surely exactly one). -/
def cell (s : Side) (x : Duo) (σ : List ℕ) : Option Node :=
  if σ = [] then none
  else (bead s x σ).bind fun v =>
    if H : ∃ k, (v.piece s s.opp (nodeLine s σ.length v.duo.2) k).isSome
    then v.piece s s.opp (nodeLine s σ.length v.duo.2) (Nat.find H) else none

/-- The domain of a vertex in the first half-plane. -/
def Node.region (v : Node) : Set ℂ := localCoord v.chart '' H

/-- The value of ψ on the disk in a bead of level `n`: 0 on odd levels, `±2λ` on even ones. -/
def cellValue (s : Side) (n : ℕ) : ℝ := if Even n then s.sign * (2 * S10.heightGap) else 0

/-! ## Lengths -/

/-- Trunk length of the whole side `s`: sum over the first beads of the lengths of their trunk side. -/
def trunkLen (s : Side) (x : Duo) : ℝ≥0∞ := ∑' k, (bead s x [k]).elim 0 fun v => S41.len 2 s.opp v.duo.1

/-- The nested lengths in the form of S42: (label, (length of the old side, length of the trunk side)). -/
def nestLens (s : Side) (x : Duo) : S42.Nest := fun σ =>
  if σ = [] then some (0, ((S41.len 2 s x.1).toReal, (trunkLen s x).toReal))
  else (bead s x σ).map fun v => (v.label, ((S41.len 2 s v.duo.1).toReal, (S41.len 2 s.opp v.duo.1).toReal))

/-- Lengths of the disk in the bead `σ`, (left, right), as functions of the nested lengths: the old side and the line. -/
def cellLens (s : Side) (N : S42.Nest) (σ : List ℕ) : ℝ × ℝ :=
  let l := ((N σ).map fun p => p.2.1).getD 0
  let m := (S42.outer (N.row σ)).toReal
  s.select (l, m) (m, l)

/-- `∫ F` over the critical disk with the lengths `(left, right)` and an independent field of constant value `v`. (First length of
S05 = right bank, `S41.Q3_disk`.) -/
def cellKernel (v : ℝ) (p : ℝ × ℝ) (F : Duo → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ d, ∫⁻ ψ, F (S41.markedField 2 d, ψ) ∂gffLaw hWin (fun _ => v) ∂S05.J 2 (p.2, p.1)

/-- Tests which do not depend on the chart: the same dilation acts on both fields. -/
def DuoInvariant (F : Duo → ℝ≥0∞) : Prop := ∀ (x : Duo) (a : ℝ), 0 < a →
  F (chg 2 hWin (mulChart a) x.1, pullAdd hWin (mulChart a) (fun _ => 0) x.2) = F x

/-! ## The disk of S05 as a pair -/

/-- The disk with its marks and a field `J` on it, read in the chart of `crit`: `0 ↦ x`, `∞ ↦ y`. The two charts of `ℍ` onto the disk are the
same up to the dilation in `S05.parentChart`; both fields are read in `S05.parentChart`. -/
def duoOf (c : ℝ) (w : S05.MarkedD × Fld dWin) : Duo :=
  (chg 2 hWin (localCoord (S05.parentChart w.1)) (S05.unitField 2 w.1.1.1), chordField c w.1.1.2 w.1.2 w.2)

/-- The number of the side in S05 (`false` = positive ray = right of the trunk), and the change between the two names of the sides:
`S07.Side.left` is the positive ray, `Side.left` the negative one. -/
def sideNo (s : Side) : Bool := s.select true false
def side7 (s : Side) : S07.Side := s.select .right .left
def ofSide7 : S07.Side → Side | .left => .right | .right => .left

/-- The child of the branch `b` which is the disk in the bead `σ`: same domain in the parent chart, side of the trunk, sign. -/
def IsChildOf (d : S05.MarkedD) (b : S07.CriticalBranch) (s : Side) (x : Duo) (σ : List ℕ) (j : ℕ) : Prop :=
  ∃ v ch, cell s x σ = some v ∧ b.exploration.offspring j = some ch ∧
    ch.chart '' IGBlueprint.D = localCoord (S05.parentChart d) '' v.region ∧
    ch.side = sideNo s ∧ (ch.positive = true ↔ Even σ.length)

/-- Trunk time at which the disk in `σ` is found, as a length: end of the bead on odd levels, start on even ones. -/
def foundAt (N : S42.Nest) (σ : List ℕ) : ℝ :=
  if Even σ.length then N.start σ else N.start σ + ((N σ).map fun p => p.2.2).getD 0

/-! ## Checks -/

theorem toBool_side7 (s : Side) : S07.toBool (side7 s) = sideNo s := by cases s <;> simp [side7, sideNo, Side.select, S07.toBool]
theorem ofSide7_side7 (s : Side) : ofSide7 (side7 s) = s := by cases s <;> simp [side7, ofSide7, Side.select]
example (ψ : HField) (s : Side) : nodeLine s 0 ψ = line ψ := by simp [nodeLine]
example (ψ : HField) : nodeLine .left 2 ψ = graphPath 4 (Word.adjacent 0 (-1)) (shift ψ S10.heightGap) := by
  simp [nodeLine, innerField, Side.select, Side.sign]
/-- Heights on the left: ψ + λ is -λ on the old side and 0 on the trunk side of a bead of even level (old side -2λ, trunk side -λ), that is
the data `S41.lineData 0 (-1)`. -/
example (l : ℝ) (e : lam 4 = l) : S41.lineData 0 (-1) = S41.heights (-l) 0 := by simp [S41.lineData, e]
example (s : Side) (x : Duo) : cell s x [] = none := by simp [cell]
example : cellValue .left 2 = -(2 * S10.heightGap) := by simp [cellValue, Side.sign]
example : cellValue .right 1 = 0 := by simp [cellValue]

end CriticalFK.S44
