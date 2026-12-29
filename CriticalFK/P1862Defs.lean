import CriticalFK.P1832Hist
import CriticalFK.S10DefsCapture
import CriticalFK.P209Sides

/-! P1862, definitions. What a typical exploration of a sphere shows of its walls (`WallFacts`), and what a fresh critical disk with a source, targets and a
fresh signed field shows of its branches (`Pieces`, `NoChain`, `CellsKept`). `Typical` is a property of one tour, `OnFresh` one of a fresh disk. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1862
open I01 P704 K13 P1832
open S10 (MarkSample heightGap)

/-- R holds for almost every tour. -/
def Typical (R : Tour → Prop) : Prop :=
  ∀ (Λ : Measure Input) (q : Kernel Input Data), IsProbabilityMeasure Λ → OnSphere Λ → IsExploration q Λ → ∀ᵐ r ∂(Λ ⊗ₘ q), R r

/-- Area of the sphere in the chart `marks`. -/
def area (r : Tour) : ST1.AreaMeasure := (framed r.1.2.1.1.1).1.2
/-- The central loop, in the chart `marks`. -/
def central (r : Tour) : Set Sph := frame r.1.2.1.1.1 '' r.1.2.1.1.2.1.trace
/-- The region of the caller n. -/
def region (r : Tour) (n : ℕ) : Set Sph := S11.callerRegion (alone r.2.1) 0 n
def sideName (b : Bool) : Side := if b then .left else .right

/-- The false walls of the signed field are the loops of the sphere, and callers of kind 0 are their sides. -/
structure WallFacts (r : Tour) : Prop where
  valid : ∀ n W, S11.comparisonWalls r.2.1.1.1 n = some W → S10.WallParity false W → W.Valid
  one : ∀ n m W W', S11.comparisonWalls r.2.1.1.1 n = some W → S10.WallParity false W → S11.comparisonWalls r.2.1.1.1 m = some W' →
    S10.WallParity false W' → W.loop.trace = W'.loop.trace → n = m
  apart : ∀ n m W W', S11.comparisonWalls r.2.1.1.1 n = some W → S10.WallParity false W → S11.comparisonWalls r.2.1.1.1 m = some W' →
    S10.WallParity false W' → n ≠ m → Disjoint W.loop.trace W'.loop.trace
  loop : ∀ n W, S11.comparisonWalls r.2.1.1.1 n = some W → S10.WallParity false W →
    ∃ a, (loops r.1).multiplicity a ≠ 0 ∧ a.val.trace = W.loop.trace
  wall : ∀ a, (loops r.1).multiplicity a ≠ 0 →
    ∃ n W, S11.comparisonWalls r.2.1.1.1 n = some W ∧ S10.WallParity false W ∧ a.val.trace = W.loop.trace
  side : ∀ n, Met r.2.1 n → (caller r.2.1 n).kind = 0 → ∃ W, S11.comparisonWalls r.2.1.1.1 (S11.callerIndex n).1 = some W ∧
    S10.WallParity false W ∧ region r n = W.side (sideName (S11.callerIndex n).2.1) ∧
      ((S11.callerIndex n).1 = r.2.1.1.2.2.1 ∨ Disjoint (central r) (region r n))
  blue : region r (rootCaller r.2.1 true) = frame r.1.2.1.1.1 '' S08.sideDomain r.1.2.1.1.2.1 r.1.2.1.1.2.2
  mass : ∀ b, 0 < (area r : Measure Sph) (region r (rootCaller r.2.1 b))

/-- I is the side of a loop of the sphere which is away from the central loop. -/
def Inner (r : Tour) (I : Set Sph) : Prop :=
  ∃ a B, (loops r.1).multiplicity a ≠ 0 ∧ P209.TwoSides a.val.trace I B ∧ central r ⊆ B

/-- What lies inside a caller lies in a cell of the full layer of its disk. -/
def InLayer (r : Tour) : Prop :=
  ∀ n, Met r.2.1 n → ∀ I, Inner r I → I ⊆ region r n → I ≠ region r n →
    ∃ i, S10.CellIndex dWin (S10.fullLayer dWin (caller r.2.1 n).node.mean (S11.unitScalar depth (alone r.2.1).1 0 n)) i ∧
      I ⊆ (quantum r.2.1 n).embed ''
        points (S10.cell dWin (S10.fullLayer dWin (caller r.2.1 n).node.mean (S11.unitScalar depth (alone r.2.1).1 0 n)) i)

/-- Only finitely many callers surround the inside of a loop. -/
def FewRegions (r : Tour) : Prop :=
  ∀ I, Inner r I → {R | ∃ n, Met r.2.1 n ∧ I ⊆ region r n ∧ R = region r n}.Finite

/-! Fresh disks. -/

/-- Random disks with source and targets: a mixture of critical disks, source and targets are independent and uniform by length. -/
def FreshMarks (P : Measure MarkSample) : Prop :=
  IsProbabilityMeasure P ∧ ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ (∀ᵐ l ∂ρ, 0 < l) ∧
    P ≪ (ρ.bind S04.criticalDisk).bind fun d => ((S11.seedLaw 0 (d.2.2 : Measure ℂ)).prod (S11.densePoolLaw 0 (d.2.2 : Measure ℂ))).map fun e => (d,e)

/-- Q holds almost surely for a fresh disk with a fresh field, for every height. -/
def OnFresh (Q : MarkSample → ℝ → Fld dWin → Prop) : Prop :=
  ∀ P, FreshMarks P → ∀ c : ℝ, ∀ᵐ w ∂P.prod (gffLaw dWin fun _ => c * heightGap), Q w.1 c w.2

section
variable (m : MarkSample) (c : ℝ) (h : Fld dWin)

/-- The branch towards the target j. -/
def br (j : ℕ) : S07.CriticalBranch := S10.fullFanBranch m.1 c m.2.1 (m.2.2 j) h

/-- k is the disk which the branch j cuts off at the jump e. -/
def Piece (j : ℕ) (e : ℝ≥0 × S07.Side) (k : S05.PinchDisk S05.D) : Prop :=
  S07.IsJump (S07.branchPath (br m c h j)) e ∧ S07.jumpComponent (br m c h j) e.1 e.2 = some k

/-- Length of the rim between the targets i and j, on the side a of the branch j (`K13.Visit.height`). -/
def between (j : ℕ) (a : S07.Side) (i : ℕ) : ℝ :=
  match a with
  | .left => arc (m.1.2.2 : Measure ℂ) (m.2.2 i) (m.2.2 j)
  | .right => arc (m.1.2.2 : Measure ℂ) (m.2.2 j) (m.2.2 i)

/-- The target i stays on the disk which the branch j cuts off at the jump e (`K13.Visit.Stays`). -/
def Stay (j : ℕ) (e : ℝ≥0 × S07.Side) (i : ℕ) : Prop :=
  S07.sidePath (S07.branchPath (br m c h j)) e.2 e.1 < between m j e.2 i ∧
    between m j e.2 i < sInf (S07.sidePath (S07.branchPath (br m c h j)) e.2 '' Iio e.1)

/-- The disks which are cut off are proper parts of the disk; and if a target stays on a negative one, then its own branch goes on inside. -/
structure Pieces : Prop where
  sub : ∀ j e k, Piece m c h j e k → S10.childDomain k ⊆ Metric.ball 0 1 ∧ S10.childDomain k ≠ Metric.ball 0 1
  nest : ∀ i j e e' k k', Piece m c h j e k → ¬0 < S07.sideJump (S07.branchPath (br m c h j)) e.2 e.1 → Stay m c h j e i → e.1 < e'.1 →
    Piece m c h i e' k' → S10.childDomain k' ⊆ S10.childDomain k

/-- No open set is contained in all disks of an infinite sequence of cuts, where each time the first target which stays is the next goal. -/
def NoChain : Prop :=
  ∀ (g : ℕ → ℕ) (e : ℕ → ℝ≥0 × S07.Side) (k : ℕ → S05.PinchDisk S05.D),
    (∀ l, Piece m c h (g l) (e l) (k l) ∧ ¬0 < S07.sideJump (S07.branchPath (br m c h (g l))) (e l).2 (e l).1 ∧ (e l).1 < (e (l + 1)).1 ∧
      (∃ i, Stay m c h (g l) (e l) i) ∧ g (l + 1) = sInf {i | Stay m c h (g l) (e l) i}) →
    ∀ O : Set ℂ, IsOpen O → O.Nonempty → ∃ l, ¬O ⊆ S10.childDomain (k l)

/-- A cell of the full layer lies inside or outside of a disk which is cut off, and if they are equal, then the jump is positive. -/
def CellsKept : Prop :=
  ∀ i, S10.CellIndex dWin (S10.fullLayer dWin c h) i → ∀ j e k, Piece m c h j e k →
    (points (S10.cell dWin (S10.fullLayer dWin c h) i) ⊆ S10.childDomain k ∨
      Disjoint (points (S10.cell dWin (S10.fullLayer dWin c h) i)) (S10.childDomain k)) ∧
    (S10.childDomain k = points (S10.cell dWin (S10.fullLayer dWin c h) i) → 0 < S07.sideJump (S07.branchPath (br m c h j)) e.2 e.1)

end

/-- The disk of the caller n with its source and targets. -/
def marks (r : Tour) (n : ℕ) : MarkSample := ((quantum r.2.1 n).disk, source r.2.1 n, target r.2.1 n)
def height (r : Tour) (n : ℕ) : ℝ := (caller r.2.1 n).node.mean
def filling (r : Tour) (n : ℕ) : Fld dWin := S11.unitScalar depth (alone r.2.1).1 0 n

/-- What is used of one tour. -/
structure Good (r : Tour) : Prop where
  shown : Realizes r.1 r.2
  walls : WallFacts r
  layer : InLayer r
  few : FewRegions r
  pieces : ∀ n, Met r.2.1 n → Pieces (marks r n) (height r n) (filling r n)
  chain : ∀ n, Met r.2.1 n → NoChain (marks r n) (height r n) (filling r n)
  kept : ∀ n, Met r.2.1 n → CellsKept (marks r n) (height r n) (filling r n)

theorem branch_eq (r : Tour) (n j : ℕ) : branchOf r.2.1 n j = br (marks r n) (height r n) (filling r n) j := rfl

theorem stays_iff {r : Tour} {V : Visit} {e : ℝ≥0 × S07.Side} {i : ℕ} :
    V.Stays r.2.1 e i ↔ Stay (marks r V.caller) (height r V.caller) (filling r V.caller) V.goal e i := by
  obtain ⟨t, a⟩ := e
  cases a <;> exact Iff.rfl

theorem region_eq (r : Tour) (n : ℕ) : region r n = (quantum r.2.1 n).embed '' Metric.ball 0 1 := rfl

end CriticalFK.P1862
