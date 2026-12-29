import CriticalFK.P508Plan
import CriticalFK.P1253

/-! P1257: repaired texts for `P508.Gap5`.
(1, installed in another form as `I01.centralStart`) The sphere recursion starts at a longest loop with a fresh uniform link, not at the
loop through the root dart, whose perimeters are of order one.
(2) The readers of a disk with either boundary colour (installed). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1257
open I01

/-! ### 1. The central loop -/

/-- Blue perimeter of the loop through the flag `(a,false)`. -/
def dartBlue {n : ℕ+} (M : ST1.Decorated n) (a : ST1.Dart n) : ℕ :=
  S03.bluePerimeter M ((ST1.interfaceGraph M.1.val M.2).connectedComponentMk (a,false))

/-- All links of the loops with the largest blue perimeter. -/
def centralDarts {n : ℕ+} (M : ST1.Decorated n) : Finset (ST1.Dart n) :=
  Finset.univ.filter fun a => ∀ b, dartBlue M b ≤ dartBlue M a

/-- A uniform one of these links, read from one number `u` of `[0,1)`. -/
def centralFlag {n : ℕ+} (M : ST1.Decorated n) (u : ℝ) : ST1.Flag n :=
  (((centralDarts M).toList[⌊u * (centralDarts M).card⌋₊]?).getD (ST1.root n), false)

/-- `rootBalancedCodes` with the root flag replaced by `centralFlag`; the number is the
seed with the key `[0,2]`, which no other reader of the trunks uses. -/
def rootCodes {n : ℕ} (x : FiniteSample n) :
    List (EmbeddedCode (ST1.representative x.1.1)) :=
  let m := markedLoop ⟨n, x,
    centralFlag (ST1.representative x.1.1) (augmentationSeed x.2 [0,2] 0)⟩
  match embeddedCut m with
  | none => []
  | some q => [
      (diskCode q.1.filling.2 (fun i => decide (augmentationSeed x.2 [0,0] i < 1/2)),q.1),
      (diskCode q.2.filling.2 (fun i => decide (augmentationSeed x.2 [0,1] i < 1/2)),q.2)]

def sphereCodes {n : ℕ} (x : FiniteSample n) :
    List (EmbeddedCode (ST1.representative x.1.1)) :=
  (rootCodes x).flatMap fun z =>
    (balancedNodes (z.1.nodes+1) z).filter (fun q => 0 < q.1.perimeter)

def trunks {n : ℕ} (x : FiniteSample n) : List S19.Trunk :=
  (sphereCodes x).map (originalTrunk x.1)

def reader (u : Seeds) (n : ℕ) : S19.TrunkReader n where
  trunks s := trunks (s,u)
  blue s i t := siteDart n (blueRepresentative s ((trunks (s,u))[i].curve t))

def diameterFailure (n : ℕ) (β C : ℝ) : Set (FiniteSample n) :=
  {x | ∃ i : Fin (trunks x).length,
    ∃ u ∈ Icc 0 (trunks x)[i].lifetime, ∃ v ∈ Icc 0 (trunks x)[i].lifetime,
      C * b n * Real.exp (-β * (trunks x)[i].band) <
        S19.primalDistance x.1 ((reader x.2 n).blue x.1 i u) ((reader x.2 n).blue x.1 i v)}

theorem centralDarts_nonempty {n : ℕ+} (M : ST1.Decorated n) : (centralDarts M).Nonempty := by
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (dartBlue M) ⟨ST1.root n, by simp⟩
  exact ⟨a, by simpa [centralDarts] using fun b => ha b (Finset.mem_univ b)⟩

/-- The selected link always lies on a longest loop. -/
theorem centralFlag_max {n : ℕ+} (M : ST1.Decorated n) {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    (centralFlag M u).1 ∈ centralDarts M := by
  have hc : 0 < ((centralDarts M).card : ℝ) := by
    exact_mod_cast (centralDarts_nonempty M).card_pos
  have hi : ⌊u * (centralDarts M).card⌋₊ < (centralDarts M).toList.length := by
    rw [Finset.length_toList, Nat.floor_lt (by positivity)]
    nlinarith
  unfold centralFlag
  rw [List.getElem?_eq_getElem hi, Option.getD_some]
  exact Finset.mem_toList.mp (List.getElem_mem hi)

/-! ### 2. The second colour
Installed as `I01.Coloured` in `I01DefsSegments`; the old names stay as aliases. -/
export I01.Coloured (ExactAt joinedAt interiorAt segmentAt pointAt curveAt)

theorem exactAt_false {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D) :
    ExactAt false J ↔ J.Exact := Iff.rfl

end CriticalFK.P1257
