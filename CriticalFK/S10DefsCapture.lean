import CriticalFK.S10DefsEnergy
import CriticalFK.S07DefsSigned
import CriticalFK.S11DefsBirths

/-! S10 finite tests of S07 full explorations. Quantum disks, offspring,
contour cuts, births and inherited-interval records are their OWNERS' types. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S10

def fullFanBranch (d : S04.DiskState) (c : ℝ) (x y : ℂ)
    (h : Fld dWin) : S07.CriticalBranch :=
  S07.branchInField ((d, x), y) (c * heightGap) h

def testedFullTrace (d : S04.DiskState) (c : ℝ) (x : ℂ) (y : ℕ → ℂ)
    (h : Fld dWin) (n : ℕ) : Set ℂ :=
  closure (frontier D ∪ ⋃ j ∈ Finset.range n,
    Set.range (fullFanBranch d c x (y j) h).exploration.geometry.full)

def childDomain (b : S05.PinchDisk S05.D) : Set ℂ := b.chart '' D

/-- Open ORIGINAL target interval in the circle order cut at the source.
This tests an interval of occurrences, not zero quantum length. -/
def originalTargets (x : ℂ) (V : Set ℂ) : Set ℂ :=
  {z | ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
    z ∈ S04.circleFrom x '' Ioo a b ∧
    S04.circleFrom x '' Ioo a b ⊆ frontier V}

def Untouched (d : S04.DiskState) (c : ℝ) (x : ℂ) (y : ℕ → ℂ)
    (h : Fld dWin) (n : ℕ) (b : S05.PinchDisk S05.D) : Prop :=
  b.positive = false ∧ Disjoint (childDomain b) (testedFullTrace d c x y h n)

def BirthDescribes (d : S04.DiskState) (c : ℝ) (x y : ℂ) (h : Fld dWin)
    (i : ℕ) (b : S05.PinchDisk S05.D) (R : S11.BirthData S05.D ℂ) : Prop :=
  R.parent = fullFanBranch d c x y h ∧ R.offspringIndex = i ∧
  R.child = some b ∧ R.cutPoint = b.root ∧ R.access = b.disk.2 ∧
  R.kind = .negative ∧
  S11.inheritedTargets (S04.turn x) R.inherited = originalTargets x (childDomain b)

def FiniteCapture (d : S04.DiskState) (c : ℝ) (x : ℂ) (y : ℕ → ℂ)
    (h : Fld dWin) : Prop :=
  ∀ a : List ℕ, a.length = 2 → IsReturn dWin c h a →
    ∃ N j i : ℕ, j < N ∧ ∃ b : S05.PinchDisk S05.D,
      (fullFanBranch d c x (y j) h).exploration.offspring i = some b ∧
      childDomain b = points (sweepNode dWin c h a).domain ∧
      Untouched d c x y h N b ∧ originalTargets x (childDomain b) = ∅ ∧
      ∃ R : S11.BirthData S05.D ℂ, BirthDescribes d c x (y j) h i b R ∧
        R.inherited = none ∧
        ∀ n ≥ N, Untouched d c x y h n b

def CapturedConversely (d : S04.DiskState) (c : ℝ) (x : ℂ) (y : ℕ → ℂ)
    (h : Fld dWin) : Prop :=
  ∀ j i b, (fullFanBranch d c x (y j) h).exploration.offspring i = some b →
    b.positive = false → originalTargets x (childDomain b) = ∅ →
      ∃ a : List ℕ, a.length = 2 ∧ IsReturn dWin c h a ∧
        childDomain b = points (sweepNode dWin c h a).domain ∧
        ∀ n ≥ j + 1, Untouched d c x y h n b

def CompactStabilization (d : S04.DiskState) (c : ℝ) (x : ℂ) (y : ℕ → ℂ)
    (h : Fld dWin) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ D → ∃ N : ℕ, ∀ n ≥ N,
    testedFullTrace d c x y h n ∩ K = drawnHalfLayers dWin c h 2 ∩ K

def UncapturedMesh (d : S04.DiskState) (c : ℝ) (x : ℂ) (y : ℕ → ℂ)
    (h : Fld dWin) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ j < n, ∀ i b,
    (fullFanBranch d c x (y j) h).exploration.offspring i = some b →
    Untouched d c x y h n b → (originalTargets x (childDomain b)).Nonempty →
      Metric.diam (closure (childDomain b)) < ε

/-- The same finite tests in a fixed physical caller chart. Birth records
remain S11 records in the disk coordinate; only their physical images change. -/
def ChartCompactStabilization (f : ℂ → ℂ) (U : Window) (d : S04.DiskState)
    (c : ℝ) (x : ℂ) (y : ℕ → ℂ) (h : Fld dWin) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ points U → ∃ N : ℕ, ∀ n ≥ N,
    (f '' testedFullTrace d c x y h n) ∩ K =
      (f '' drawnHalfLayers dWin c h 2) ∩ K

def ChartUncapturedMesh (f : ℂ → ℂ) (d : S04.DiskState) (c : ℝ)
    (x : ℂ) (y : ℕ → ℂ) (h : Fld dWin) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ j < n, ∀ i b,
    (fullFanBranch d c x (y j) h).exploration.offspring i = some b →
    Untouched d c x y h n b → (originalTargets x (childDomain b)).Nonempty →
      Metric.diam (f '' closure (childDomain b)) < ε

example (x : ℂ) : originalTargets x ∅ = ∅ := by
  ext z
  simp only [originalTargets, mem_setOf_eq, frontier_empty, mem_empty_iff_false, iff_false]
  rintro ⟨a, b, ha, hab, hb, hz, hsub⟩
  exact hsub hz

end CriticalFK.S10
