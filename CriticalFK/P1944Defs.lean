import CriticalFK.P1854Plan
import CriticalFK.P1864Cells
import CriticalFK.P1864Slots

/-! P1944: definitions for `P1854.Gap5` (births of the pair of fans = callers of J').
* `Read`: the disk at an address, in its place, is a chart of the domain D and reads there the real field and the scalar field T with the mean m.
* `Kids`: in one disk: the fresh children below a birth are the cells of the second generation of the sweep of its field.
* `Twin`: the second generation of the sweep, in the disk and in the domain.
* `WallTree`: the nodes (wall, side, even address) of the field J' as a tree, and what is asked of them. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1944
open P1854
open S10 (heightGap HalfNode sweepNode AuxiliaryField)
open S11 (QuantumChart comparisonWalls wallTrace)
open P231 (swp)
open P214 (Live)

/-! ### Charts -/

/-- **The disk at A, in its place, reads the domain D**: it is a uniformization, the real field gives the disk, and the field T of D with the mean m gives
the field of the gift. -/
structure Read (S : Scene) (τ : Tapes) (A : Adr) (D : Window) (m : ℝ) (T : Fld D) : Prop where
  pos : 0 < lenAt S τ A
  fits : P223.Fits (chartAt S τ A) D
  liou : (chartAt S τ A).Pulls 2 S.real (S05.unitField 2 (diskAt S τ A))
  scalar : (chartAt S τ A).Pulls 0 T (shift (giftAt S τ A).field (m * heightGap))

/-- The piece (with chart, side and sign) of the child number i. -/
def piece (w : P650.Smp) (i : ℕ) : Option (S05.PinchDisk S05.D) := P650.pc w (S48.bySize (P650.path w) i)

/-! ### One disk -/

/-- The map of the disk at `B ++ r` into the disk at B; r is read from its end. -/
def relRev (z : Germ) (τ : Tape) (B : List ℕ) : List ℕ → ℂ → ℂ
  | [] => id
  | i :: r => relRev z τ B r ∘ (P650.step (smp z τ (B ++ r.reverse))).map (S48.bySize (P650.path (smp z τ (B ++ r.reverse))) i)
def rel (z : Germ) (τ : Tape) (B r : List ℕ) : ℂ → ℂ := relRev z τ B r.reverse

/-- `B ++ r` lives on the rim of the birth B, and its child i is a fresh birth. -/
def Fresh (z : Germ) (τ : Tape) (B r : List ℕ) (i : ℕ) : Prop := (gift z τ (B ++ r)).rim.birth = B ∧ Born z τ (B ++ r ++ [i])

/-- **Second generation.** The fresh children below the birth B are the cells of the second generation of the sweep of the field of B (constant 0). -/
structure Kids (z : Germ) (τ : Tape) (B : List ℕ) : Prop where
  down : ∀ r i c, Fresh z τ B r i → piece (smp z τ (B ++ r)) i = some c → ∃ s : List ℕ, s.length = 2 ∧
    (sweepNode dWin 0 (gift z τ B).field s).present = true ∧
    points (sweepNode dWin 0 (gift z τ B).field s).domain = rel z τ B (r ++ [i]) '' Metric.ball 0 1 ∧
    (sweepNode dWin 0 (gift z τ B).field s).mean * heightGap = S44.cutConst 0 c
  up : ∀ s : List ℕ, s.length = 2 → (sweepNode dWin 0 (gift z τ B).field s).present = true → ∃ r i c, Fresh z τ B r i ∧
    piece (smp z τ (B ++ r)) i = some c ∧ points (sweepNode dWin 0 (gift z τ B).field s).domain = rel z τ B (r ++ [i]) '' Metric.ball 0 1 ∧
    (sweepNode dWin 0 (gift z τ B).field s).mean * heightGap = S44.cutConst 0 c

/-- The branch from the source of the birth B to its target j. -/
def rayAt (z : Germ) (τ : Tape) (B : List ℕ) (j : ℕ) : S07.CriticalBranch :=
  ray (birthDisk (gift z τ B).disk (τ.1 B 0)) (gift z τ B).field (τ.1 B (j + 1))
/-- What a branch cuts off and what is a birth: loops, and pieces without an interval of the old rim. -/
def NewPiece (x : ℂ) (c : S05.PinchDisk S05.D) : Prop := c.positive = true ∨ S10.originalTargets x (S10.childDomain c) = ∅

/-- **Family**: the fresh children below the birth B are the new pieces of the branches from its source to its targets. -/
structure Family (z : Germ) (τ : Tape) (B : List ℕ) : Prop where
  down : ∀ r i c, Fresh z τ B r i → piece (smp z τ (B ++ r)) i = some c → ∃ j k c', (rayAt z τ B j).exploration.offspring k = some c' ∧
    NewPiece (birthDisk (gift z τ B).disk (τ.1 B 0)).2 c' ∧ S10.childDomain c' = rel z τ B (r ++ [i]) '' Metric.ball 0 1 ∧
    S44.cutConst 0 c' = S44.cutConst 0 c
  up : ∀ j k c', (rayAt z τ B j).exploration.offspring k = some c' → NewPiece (birthDisk (gift z τ B).disk (τ.1 B 0)).2 c' →
    ∃ r i c, Fresh z τ B r i ∧ piece (smp z τ (B ++ r)) i = some c ∧ S10.childDomain c' = rel z τ B (r ++ [i]) '' Metric.ball 0 1 ∧
      S44.cutConst 0 c' = S44.cutConst 0 c

/-- **Rays and sweep** for a disk d, a field h and a mark m (source, targets): the new pieces of the branches are the cells of the second generation. -/
structure Shown (d : S05.D) (h : Fld dWin) (m : Mark) : Prop where
  down : ∀ j k c, (ray (birthDisk d (m 0)) h (m (j + 1))).exploration.offspring k = some c → NewPiece (birthDisk d (m 0)).2 c →
    ∃ s : List ℕ, s.length = 2 ∧ (sweepNode dWin 0 h s).present = true ∧ points (sweepNode dWin 0 h s).domain = S10.childDomain c ∧
      (sweepNode dWin 0 h s).mean * heightGap = S44.cutConst 0 c
  up : ∀ s : List ℕ, s.length = 2 → (sweepNode dWin 0 h s).present = true → ∃ j k c,
    (ray (birthDisk d (m 0)) h (m (j + 1))).exploration.offspring k = some c ∧ NewPiece (birthDisk d (m 0)).2 c ∧
      points (sweepNode dWin 0 h s).domain = S10.childDomain c ∧ (sweepNode dWin 0 h s).mean * heightGap = S44.cutConst 0 c

/-! ### Disk and domain -/

/-- **The second generation of the sweep is the same in the disk (field h, constant 0) and in the domain D (field T, constant m)**, read in the chart q. -/
structure Twin (q : QuantumChart) (h : Fld dWin) (D : Window) (m : ℝ) (T : Fld D) : Prop where
  down : ∀ s : List ℕ, s.length = 2 → (sweepNode dWin 0 h s).present = true → ∃ s' : List ℕ, s'.length = 2 ∧
    (sweepNode D m T s').present = true ∧ points (sweepNode D m T s').domain = pt ⁻¹' (q.embed '' points (sweepNode dWin 0 h s).domain) ∧
    (sweepNode D m T s').mean = m + (sweepNode dWin 0 h s).mean
  up : ∀ s' : List ℕ, s'.length = 2 → (sweepNode D m T s').present = true → ∃ s : List ℕ, s.length = 2 ∧
    (sweepNode dWin 0 h s).present = true ∧ points (sweepNode D m T s').domain = pt ⁻¹' (q.embed '' points (sweepNode dWin 0 h s).domain) ∧
    (sweepNode D m T s').mean = m + (sweepNode dWin 0 h s).mean

/-! ### The walls -/

/-- A node of J' which a caller of kind 0 or 2 names: wall number w, side s, even address a; r is the number of the central wall. -/
structure Canon (J : AuxiliaryField) (r w : ℕ) (s : Side) (a : List ℕ) (W : S10.Wall) : Prop where
  wall : comparisonWalls J w = some W
  parity : S10.WallParity false W
  away : w = r ∨ Disjoint (wallTrace (comparisonWalls J) r) (W.side s)
  present : (swp J W s a).present = true
  even : Even a.length

/-- Two nodes with one domain: the fields differ by a constant and the means by the same one. -/
def SameNode (N N' : HalfNode) : Prop := ∃ (h : N'.domain = N.domain) (κ : ℝ), N'.field = shift (h ▸ N.field) κ ∧ N'.mean * heightGap = N.mean * heightGap + κ

/-- **What is asked of the walls of J'** with the central wall r. -/
structure WallTree (J : AuxiliaryField) (r : ℕ) : Prop where
  /-- every chart of a node is tame: infinity is not on the rim -/
  tame : ∀ w s a W, Canon J r w s a W → ∀ q : QuantumChart, P223.Fits q (swp J W s a).domain → P227.Tame q (swp J W s a).domain
  int : ∀ w s a W, Canon J r w s a W → ∃ k : ℤ, (swp J W s a).mean = k
  /-- live nodes have the mean of the side, the others differ by 2 -/
  live : ∀ w s a W, Canon J r w s a W → (Live (swp J W s a) ↔ (swp J W s a).mean = S10.baseMean W s)
  /-- a finished node is the side of a wall; the side is `left` if the mean has gone down -/
  term : ∀ w s a W, Canon J r w s a W → Live (swp J W s a) → ∀ s' : List ℕ, s'.length = 2 → (swp J W s (a ++ s')).present = true →
    (swp J W s (a ++ s')).mean ≠ (swp J W s a).mean → ∃ x t X, Canon J r x t [] X ∧ SameNode (swp J W s (a ++ s')) (swp J X t []) ∧
      (t = .left ↔ (swp J W s (a ++ s')).mean < (swp J W s a).mean)
  /-- one domain, one node up to a constant -/
  same : ∀ w s a W w' s' a' W', Canon J r w s a W → Canon J r w' s' a' W' → (swp J W s a).domain = (swp J W' s' a').domain →
    SameNode (swp J W s a) (swp J W' s' a')
  /-- one domain, one side of one wall -/
  name : ∀ w s W w' s' W', comparisonWalls J w = some W → S10.WallParity false W → comparisonWalls J w' = some W' → S10.WallParity false W' →
    S10.sideWindow W s = S10.sideWindow W' s' → w = w' ∧ s = s'
  /-- induction: from the two central sides over the second generations and over the names of finished nodes -/
  ind : ∀ P : ℕ → Side → List ℕ → Prop, (∀ s, P r s []) →
    (∀ w s a W s', Canon J r w s a W → Live (swp J W s a) → P w s a → s'.length = 2 → (swp J W s (a ++ s')).present = true → P w s (a ++ s')) →
    (∀ w s a W x t X, Canon J r w s a W → P w s a → Canon J r x t [] X → (swp J W s a).domain = (swp J X t []).domain → P x t []) →
    ∀ w s a W, Canon J r w s a W → P w s a

end CriticalFK.P1944
