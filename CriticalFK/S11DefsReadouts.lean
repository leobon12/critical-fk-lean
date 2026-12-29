import CriticalFK.S11DefsFamilies
import CriticalFK.S11DefsBirths
import CriticalFK.S07DefsContinuations
import CriticalFK.S05DefsGeometry
import CriticalFK.S05DefsBoundary

noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S11

/-- The chart f takes values in the sphere (`pt` for the unit disk itself). -/
def branchSegment (b : S07.CriticalBranch) (f : ℂ → Sph)
    (s t : ℝ≥0) : DirectedPortion :=
  Curve.ofFun fun u => f (b.exploration.geometry.trunk
    (((s : ℝ) + u * ((t : ℝ) - s)).toNNReal))

def fullSegment (b : S07.CriticalBranch) (f : ℂ → Sph)
    (s t : ℝ≥0) : DirectedPortion :=
  Curve.ofFun fun u => f (b.exploration.geometry.full
    (((b.exploration.geometry.complete s : ℝ) + u *
      ((b.exploration.geometry.complete t : ℝ) - b.exploration.geometry.complete s)).toNNReal))

/-- `S05.primeAccess` for a sphere-valued chart. -/
def spherePrimeAccess (f : ℂ → Sph) (p : ℂ) : Filter Sph :=
  Filter.map f (𝓝[IGBlueprint.D] p)

def originalTargets (ch : S05.PinchDisk S05.D) : Set ℂ :=
  {y | y ∈ S04.boundaryCircle ∧ S05.targetCollar (ch.chart '' IGBlueprint.D) y}

def InheritedIntervalSpec (b : S07.CriticalBranch) (ch : S05.PinchDisk S05.D)
    (I : TargetInterval ℂ) : Prop :=
  I.left ∈ S04.boundaryCircle ∧ I.right ∈ S04.boundaryCircle ∧
  S04.turn b.parent.source I.left < S04.turn b.parent.source I.right ∧
  (∀ᵐ y ∂b.parent.boundary,
    y ∈ originalTargets ch ↔ y ∈ I.carrier (S04.turn b.parent.source)) ∧
  b.parent.boundary {I.left, I.right} = 0

def inheritedInterval (b : S07.CriticalBranch) (ch : S05.PinchDisk S05.D) :
    Option (TargetInterval ℂ) :=
  if b.parent.boundary (originalTargets ch) = 0 then none
  else if h : ∃ I, InheritedIntervalSpec b ch I then some h.choose else none

structure LocalBirthView where
  positive : Bool
  internalReturn : Bool
  localDomain : Window
  root : Option Sph
  pinchAccess : Option (Filter Sph)
  side : Bool
  inherited : Option (IntervalEnd Sph × IntervalEnd Sph)
  toCut : List (DirectedRecord Sph)
  earlierDiscovery : Bool

def birthView (b : S07.CriticalBranch) (q : QuantumChart) (K : Set Sph)
    (V U : Window) (anchors : List DirectedPortion) (cuts : List ℂ)
    (first : ℝ≥0) (ch : S05.PinchDisk S05.D) : LocalBirthView :=
  let D : Set Sph := q.embed '' (ch.chart '' IGBlueprint.D)
  let root := q.embed ch.root
  { positive := ch.positive
    internalReturn := decide (ch.positive = false ∧ closure D ⊆ onSphere U ∧
      b.parent.boundary (originalTargets ch) = 0)
    localDomain := win (pt ⁻¹' D ∩ points V)
    root := if root ∈ onSphere V then some root else none
    pinchAccess := if root ∈ onSphere V then
      some (spherePrimeAccess (q.embed ∘ ch.chart) (ch.prime 0)) else none
    side := ch.side
    inherited := (inheritedInterval b ch).map fun I =>
      (codeIntervalEnd q V cuts b.parent.source I.left,
       codeIntervalEnd q V cuts b.parent.source I.right)
    toCut := anchoredReadout K V (q.embed '' IGBlueprint.D)
      (q.sphereMap ∘ S10.chordChart dWin (pt b.parent.source) (pt b.parent.target)) anchors
      (branchSegment b q.embed 0 ch.time)
    earlierDiscovery := decide (ch.time < first) }

def LocalBirthFamily := Set LocalBirthView

def localBirthFamily (d : DepthReader) (w : ComparisonSample) (s : ℕ)
    (K : Set ℂ) (V U : Window) (anchors : List DirectedPortion)
    (cuts : ℕ → List ℂ) : LocalBirthFamily :=
  {r | ∃ n j k ch, Present d w.1 s n ∧
    let b := fullBranch d w s n ((w.2 s n).2 j)
    b.exploration.offspring k = some ch ∧
    (closure ((w.1.quantum s n).embed '' (ch.chart '' IGBlueprint.D)) ∩ pt '' K).Nonempty ∧
    r = birthView b (w.1.quantum s n) (pt '' K) V U anchors (cuts n)
      (sInf {t : ℝ≥0 | (w.1.quantum s n).embed
        (b.exploration.geometry.trunk t) ∈ onSphere V}) ch}

/-- Matching full records retain loop tours, not just the trunk trace. -/
def MatchedInternalSegments (w : ComparisonSample) (d : DepthReader)
    (s n j r m k : ℕ) (a b c e : ℝ≥0) (U : Window) : Prop :=
  Present d w.1 s n ∧ Present d w.1 r m ∧ a ≤ b ∧ c ≤ e ∧
  let B := fullBranch d w s n ((w.2 s n).2 j)
  let C := fullBranch d w r m ((w.2 r m).2 k)
  (b : ℝ≥0∞) < B.exploration.lifetime ∧ (e : ℝ≥0∞) < C.exploration.lifetime ∧
  branchSegment B (w.1.quantum s n).embed a b = branchSegment C (w.1.quantum r m).embed c e ∧
  fullSegment B (w.1.quantum s n).embed a b = fullSegment C (w.1.quantum r m).embed c e ∧
  (fullSegment B (w.1.quantum s n).embed a b).trace ⊆ onSphere U

def frontierDomainRetained (b : S07.CriticalBranch) (f : ℂ → Sph)
    (t : ℝ≥0) (U : Window) : Prop :=
  ∃ post, b.exploration.remaining t = some post ∧
    closure (f '' (post.chart '' IGBlueprint.D)) ⊆ onSphere U

def localIncrement (v : S07.CornerPath) (a : S07.Side) (s t : ℝ≥0)
    (deleted : Finset (ℝ≥0 × S07.Side)) : ℝ :=
  S07.sidePath v a t - S07.sidePath v a s -
    ∑ j ∈ deleted, if j.2 = a ∧ j.1 ∈ Ioc s t then S07.sideJump v a j.1 else 0

example (b : S07.CriticalBranch) (ch : S05.PinchDisk S05.D)
    (h : b.parent.boundary (originalTargets ch) = 0) : inheritedInterval b ch = none := by
  rw [inheritedInterval, if_pos h]
example (v : S07.CornerPath) (a : S07.Side) (s t : ℝ≥0) :
    localIncrement v a s t ∅ = S07.sidePath v a t - S07.sidePath v a s := by
  simp [localIncrement]

end CriticalFK.S11
