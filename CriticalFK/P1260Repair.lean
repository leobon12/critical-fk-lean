import CriticalFK.P508Plan
import CriticalFK.P1253
import CriticalFK.P1256

/-! P1260: `P508.Gap8` for an arbitrary start rule of the two root disks. The rule `rootStart` gives back the old text; a repair of
`I01.rootBalancedCodes` only has to name another rule. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1260
open I01

/-- The flag at which the loop between the two root disks is cut. -/
abbrev StartRule := (n : ℕ) → FiniteSample n → ST1.Flag (ST4.size n)

/-- The rule inside `I01.rootBalancedCodes`: a uniform link of the central loops (`I01.centralStart`). -/
def rootStart : StartRule := fun _ x => centralStart x

def rootCodes (S : StartRule) {n : ℕ} (x : FiniteSample n) :
    List (EmbeddedCode (ST1.representative x.1.1)) :=
  let m := markedLoop ⟨n, x, S n x⟩
  match embeddedCut m with
  | none => []
  | some q => [
      (diskCode q.1.filling.2 (fun i => decide (augmentationSeed x.2 [0,0] i < 1/2)),q.1),
      (diskCode q.2.filling.2 (fun i => decide (augmentationSeed x.2 [0,1] i < 1/2)),q.2)]

def sphereCodes (S : StartRule) {n : ℕ} (x : FiniteSample n) :
    List (EmbeddedCode (ST1.representative x.1.1)) :=
  (rootCodes S x).flatMap fun z =>
    (balancedNodes (z.1.nodes+1) z).filter (fun q => 0 < q.1.perimeter)

/-- The original vertex read at time `t` of the trunk of the code `z`. -/
def siteAt {n : ℕ} (x : FiniteSample n) (z : EmbeddedCode (ST1.representative x.1.1)) (t : ℝ) :
    S19.FiniteDart n :=
  siteDart n (blueRepresentative x.1 ((originalTrunk x.1 z).curve t))

/-- Every original vertex lies near a trunk of band at most `K`. -/
def coarseCover (S : StartRule) (n : ℕ) (ε : ℝ) (K : ℕ) : Set (FiniteSample n) :=
  {x | P1256.Covers x.1 (ε * b n) K (sphereCodes S x)}

def diameterFailure (S : StartRule) (n : ℕ) (β C : ℝ) : Set (FiniteSample n) :=
  {x | ∃ z ∈ sphereCodes S x, ∃ u ∈ Icc 0 (originalTrunk x.1 z).lifetime,
    ∃ v ∈ Icc 0 (originalTrunk x.1 z).lifetime,
      C * b n * Real.exp (-β * (originalTrunk x.1 z).band) <
        S19.primalDistance x.1 (siteAt x z u) (siteAt x z v)}

/-- The first clause of `I01.U10_10_trunks` (whole trunks); the second is not needed here. -/
def TrunkDecay (S : StartRule) : Prop := ∃ β > 0, ∀ η > 0, ∃ C > 0, ∀ᶠ n in atTop,
  finiteLaw n (diameterFailure S n β C) ≤ ENNReal.ofReal η

theorem sphereCodes_rootStart {n : ℕ} (x : FiniteSample n) :
    sphereCodes rootStart x = sphereBalancedCodes x := by
  have h : rootCodes rootStart x = rootBalancedCodes x := by
    unfold rootCodes rootBalancedCodes rootStart
    dsimp only
    cases embeddedCut (markedLoop ⟨n, x, centralStart x⟩) <;> rfl
  unfold sphereCodes sphereBalancedCodes
  rw [h]

/-- At the rule `rootStart` this is the event of `P508.Gap8`. -/
theorem coarseCover_rootStart (n : ℕ) (ε : ℝ) (K : ℕ) :
    coarseCover rootStart n ε K = P508.coarseCover n ε K := by
  ext x
  rw [P1256.mem_coarseCover]
  change P1256.Covers x.1 (ε * b n) K (sphereCodes rootStart x) ↔ _
  rw [sphereCodes_rootStart]

end CriticalFK.P1260
