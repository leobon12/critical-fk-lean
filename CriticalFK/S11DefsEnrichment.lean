import CriticalFK.S11DefsFrontiers
import CriticalFK.S07DefsRecursiveLaws

noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S11

/-- One alternative contains the ENTIRE target family and its birth records. -/
structure BirthFamilyPattern where
  targets : TargetFamilyPattern
  births : LocalBirthFamily

/-- `FiniteTargetFamilies` with the births; the same margin window and the same
commonness of whole internal subtrees. -/
def FiniteBirthFamilies (d : DepthReader) (w : ComparisonSample)
    (K : Set ℂ) (V U : Window) : Prop :=
  ∃ W : Window, Margin V W U ∧
  ∃ anchors : List DirectedPortion, ∃ origins : ℕ → DepthOrigins,
    ∃ cuts : ℕ → ℕ → List ℂ, ValidDepthOrigins K U origins ∧
      AnchorsComplete d w K V U anchors ∧
    (∃ alternatives : List BirthFamilyPattern,
      (∀ s, ∃ R ∈ alternatives,
        RealizesTargetFamily d w K V W anchors origins R.targets s ∧
        localBirthFamily d w s K V U anchors (cuts s) = R.births) ∧
      ∀ R ∈ alternatives, ∀ S ∈ alternatives, R.targets.internal = S.targets.internal) ∧
    CommonInternalSubtrees d w K W U

/-- Same physical boundary piece with the same interior bank. Agreement of
two opposite banks is deliberately not asserted by this relation. -/
def SameSideArc (A B : Window) (V : Window) (arc : Set Sph) : Prop :=
  arc ⊆ onSphere V ∧ arc ⊆ frontier (onSphere A) ∧ arc ⊆ frontier (onSphere B) ∧
  points A ∩ points V = points B ∩ points V

/-- Off the designated finite sets F, G ("away from finitely many designated crossing
jumps", p. 108) every jump of B on (a,b] has a partner among the jumps of C on (c,e]: at the
same point of the common trunk segment, on the same side, of the same sign, cutting off the
same physical component, whose closure is in U. Repair:
before, F and G were the jumps whose component is not in U. A component in U can be
closed off by the path BEFORE the segment, and then its size is not that of the partner. -/
def SharedJumps (B C : S07.CriticalBranch) (f g : ℂ → Sph) (a b c e : ℝ≥0) (U : Window)
    (F G : Finset (ℝ≥0 × S07.Side)) : Prop :=
  ∀ t side ch, t ∈ Ioc a b → S07.jumpComponent B t side = some ch → (t, side) ∉ F →
    closure (f '' (ch.chart '' IGBlueprint.D)) ⊆ onSphere U ∧
    ∃ t' ∈ Ioc c e, (t', side) ∉ G ∧ ∃ dh, S07.jumpComponent C t' side = some dh ∧
      f (B.exploration.geometry.trunk t) = g (C.exploration.geometry.trunk t') ∧
      ch.positive = dh.positive ∧
      f '' (ch.chart '' IGBlueprint.D) = g '' (dh.chart '' IGBlueprint.D)

/-- Whole remaining domain, tip access and directed target access agree.
The two pre-existing exterior perimeter origins are not equated. -/
def SameFrontier (B C : S07.CriticalBranch) (f g : ℂ → Sph)
    (a c : ℝ≥0) (U : Window) : Prop :=
  ∃ X Y, B.exploration.remaining a = some X ∧ C.exploration.remaining c = some Y ∧
    f '' (X.chart '' IGBlueprint.D) = g '' (Y.chart '' IGBlueprint.D) ∧
    closure (f '' (X.chart '' IGBlueprint.D)) ⊆ onSphere U ∧
    spherePrimeAccess (f ∘ X.chart) X.source = spherePrimeAccess (g ∘ Y.chart) Y.source ∧
    spherePrimeAccess (f ∘ X.chart) X.target = spherePrimeAccess (g ∘ Y.chart) Y.target

/-- Chart-free view of an ACTUAL S07 recursive launch. Parameterized paths
are recorded only before killing; values after lifetime are not data. -/
structure UnchartedLaunch where
  domain : Set Sph
  source : Sph
  target : Sph
  lifetime : ℝ≥0∞
  lengths : ℝ≥0 → Option (ℝ × ℝ)
  trunk : ℝ≥0 → Option Sph
  tours : ℝ≥0 → Option DirectedPortion

def unchartedLaunch (f : ℂ → Sph) (s : S07.LaunchState) : UnchartedLaunch :=
  let b := s.branch
  let e := f ∘ s.intoAncestor
  { domain := e '' IGBlueprint.D
    source := e b.parent.source
    target := e b.parent.target
    lifetime := b.exploration.lifetime
    lengths := fun t => if (t : ℝ≥0∞) < b.exploration.lifetime then
      some (b.exploration.lengths.val t) else none
    trunk := fun t => if (t : ℝ≥0∞) < b.exploration.lifetime then
      some (e (b.exploration.geometry.trunk t)) else none
    tours := fun t => if (t : ℝ≥0∞) < b.exploration.lifetime then
      some (fullSegment b e 0 t) else none }

/-- The disk which is cut off at the jump with label k of the length path. -/
def jumpChild (b : S07.CriticalBranch) (k : ℕ) : Option (S05.PinchDisk S05.D) :=
  (S07.cutIndex b k).bind b.exploration.offspring

/-- `S07.descend` with jump labels as addresses. -/
def jumpDescend (u : S07.Node → ℝ) :
    S07.Node → Option S07.LaunchState → S07.Node → Option S07.LaunchState
  | _, none, _ => none
  | _, some s, [] => some s
  | v, some s, k :: rest =>
    match jumpChild s.branch k with
    | none => none
    | some ch => jumpDescend u (v ++ [k]) (some (S07.childLaunch s ch (u (v ++ [k])))) rest

def jumpStates (d : S05.D) (c : ℝ) (J : Fld dWin) (u : S07.Node → ℝ) :
    S07.Node → Option S07.LaunchState :=
  jumpDescend u [] (some (S07.initialLaunch (S07.freshMarked d (u [])) c J))

/-- The future tree of a caller. A node is a list of JUMP labels of the length paths of
its ancestors, as in `S07.TreeMarkedLaw`, and so are the addresses of the fractions u.
Repair: before, a node was a list of rational probes of the CHART.
The charts of two copies of one caller may differ by a disk automorphism, and then the
same probe lies in different components. -/
def callerFuture (d : DepthReader) (w : ComparisonSample) (s n : ℕ)
    (u : S07.Node → ℝ) : S07.Node → Option UnchartedLaunch :=
  fun v => (jumpStates ((w.1.quantum s n).disk, (w.2 s n).1)
    ((slotCaller d w.1 s n).node.mean * S10.heightGap) (unitScalar d w.1 s n) u v).map
      (unchartedLaunch (w.1.quantum s n).embed)

/-- The swept increments and the elapsed clocks agree off ANY designated finite sets which
contain all jumps without a partner; a common whole frontier gives the absolute path.
That such finite sets exist is geometry: `SegmentGroupings`. The absolute path is asserted
for a genuine block a < b only. -/
def SegmentReadouts (d : DepthReader) (w : ComparisonSample) (U : Window) : Prop :=
  ∀ s n j r m k a b c e, MatchedInternalSegments w d s n j r m k a b c e U →
    let B := fullBranch d w s n ((w.2 s n).2 j)
    let C := fullBranch d w r m ((w.2 r m).2 k)
    let f := (w.1.quantum s n).embed
    let g := (w.1.quantum r m).embed
    ∀ F G : Finset (ℝ≥0 × S07.Side),
      SharedJumps B C f g a b c e U F G → SharedJumps C B g f c e a b U G F →
      (∀ side, localIncrement (S07.branchPath B) side a b F =
        localIncrement (S07.branchPath C) side c e G) ∧
      elapsedClock (S07.branchPath B) a b F = elapsedClock (S07.branchPath C) c e G ∧
      (SameFrontier B C f g a c U → F = ∅ → G = ∅ → a < b → ∀ δ : ℝ≥0, δ ≤ b - a →
        B.exploration.lengths.val (a + δ) = C.exploration.lengths.val (c + δ))

/-- The segments match also a little before their beginning, or both begin at one common
source. Where two branches merge, their frontiers differ up to the tip, and infinitely many
small components after that time are closed off by the two different pasts. -/
def MatchedWithRoom (w : ComparisonSample) (d : DepthReader)
    (s n j r m k : ℕ) (a b c e : ℝ≥0) (U : Window) : Prop :=
  MatchedInternalSegments w d s n j r m k a b c e U ∧
  ((a = 0 ∧ c = 0 ∧ sourcePoint w s n = sourcePoint w r m) ∨
    ∃ a' < a, ∃ c' < c, MatchedInternalSegments w d s n j r m k a' b c' e U)

/-- Finitely many designated jumps are enough on a matched segment, and none is needed if
the whole remaining frontiers agree (p. 108: "complementary-domain identifications for any
finite matched path/order list have only finitely many crossing groupings, by Jordan
continuity, macroscopic-piece finiteness and the common local obstacles"). -/
def SegmentGroupings (d : DepthReader) (w : ComparisonSample) (U : Window) : Prop :=
  ∀ s n j r m k a b c e,
    let B := fullBranch d w s n ((w.2 s n).2 j)
    let C := fullBranch d w r m ((w.2 r m).2 k)
    let f := (w.1.quantum s n).embed
    let g := (w.1.quantum r m).embed
    (MatchedWithRoom w d s n j r m k a b c e U → ∃ F G : Finset (ℝ≥0 × S07.Side),
      SharedJumps B C f g a b c e U F G ∧ SharedJumps C B g f c e a b U G F) ∧
    (MatchedInternalSegments w d s n j r m k a b c e U → SameFrontier B C f g a c U →
      SharedJumps B C f g a b c e U ∅ ∅ ∧ SharedJumps C B g f c e a b U ∅ ∅)

def LocalLengthReadouts (d : DepthReader) (w : ComparisonSample) (U : Window) : Prop :=
  (∀ s n r m V arc, Present d w.1 s n → Present d w.1 r m → V ≤ U →
    MeasurableSet arc → SameSideArc (slotCaller d w.1 s n).node.domain
      (slotCaller d w.1 r m).node.domain V arc →
    (localBoundaryMeasure w s n V).restrict arc =
      (localBoundaryMeasure w r m V).restrict arc) ∧
  (∀ s n j, Present d w.1 s n →
    FrontierCoverage (S07.branchPath (fullBranch d w s n ((w.2 s n).2 j)))) ∧
  SegmentReadouts d w U

def LocalClocks (d : DepthReader) (w : ComparisonSample) : Prop :=
  ∀ s n j, Present d w.1 s n →
    let v := S07.branchPath (fullBranch d w s n ((w.2 s n).2 j))
    (∀ T : ℝ≥0, (T : ℝ≥0∞) < v.1 → UniformClock v T) ∧
    ∀ (F : Finset (ℝ≥0 × S07.Side)) (a b : ℝ≥0),
      a ≤ b → (b : ℝ≥0∞) < v.1 → elapsedClock v a b F = (b : ℝ) - a

def SharedInternalFutures (d : DepthReader) (w : ComparisonSample)
    (U : Window) (u : S07.Node → ℝ) : Prop :=
  ∀ s n r m, Present d w.1 s n → Present d w.1 r m →
    InternalCaller (slotCaller d w.1 s n) (points U) →
    SameCaller (slotCaller d w.1 s n) (slotCaller d w.1 r m) →
    sourcePoint w s n = sourcePoint w r m →
      callerFuture d w s n u = callerFuture d w r m u

/-- Full path equality for a complete internal caller, including its own
quantum clock origin. Both physical parametrizations are read, not replaced. -/
def SameFullBranch (B C : S07.CriticalBranch) (f g : ℂ → Sph) : Prop :=
  B.exploration.lifetime = C.exploration.lifetime ∧
  ∀ t : ℝ≥0, (t : ℝ≥0∞) < B.exploration.lifetime →
    B.exploration.lengths.val t = C.exploration.lengths.val t ∧
    f (B.exploration.geometry.trunk t) = g (C.exploration.geometry.trunk t) ∧
    fullSegment B f 0 t = fullSegment C g 0 t

/-- D is a caller of the hierarchy below C, up to the base wall from which its least
address starts. -/
def Descends (C D : UnroutedCaller) : Prop :=
  ∃ a : List ℕ, let A := C.address ++ a
    SameCaller D ⟨C.root, A, if A = [] then 0 else if Even A.length then 2 else 1,
      C.interiorSide, 0⟩

/-- The canonical future uses the ALREADY DRAWN caller sources and target
pools. Quantification over ordered copy pairs gives both directions; exact
domains preserve their nesting and hence the uncharted descendant tree.
This does not independently resample overlapping descendants. The callers inside C are
those of the hierarchy below C, and those whose own base wall has its disk in U (closure
on the sphere: a side around infinity, which may be a marked point, is no such disk).
Repair: before, ALL callers of copy s in the domain of C were asked
for in copy r. The same cell is also reached from other base walls around U, with the
other side tag; whether such a wall exists depends on the exterior of U. -/
def CanonicalInternalFutures (d : DepthReader) (w : ComparisonSample) (U : Window) : Prop :=
  ∀ s n r m, Present d w.1 s n → Present d w.1 r m →
    InternalCaller (slotCaller d w.1 s n) (points U) →
    SameCaller (slotCaller d w.1 s n) (slotCaller d w.1 r m) →
    ∀ i, Present d w.1 s i →
      points (slotCaller d w.1 s i).node.domain ⊆ points (slotCaller d w.1 s n).node.domain →
      (Descends (slotCaller d w.1 s n) (slotCaller d w.1 s i) ∨
        closure (onSphere (slotCaller d w.1 s i).root.domain) ⊆ onSphere U) →
      ∃ k, Present d w.1 r k ∧
        SameCaller (slotCaller d w.1 s i) (slotCaller d w.1 r k) ∧
        sourcePoint w s i = sourcePoint w r k ∧
        range (targetPoint w s i) = range (targetPoint w r k) ∧
        ∀ j l, targetPoint w s i j = targetPoint w r k l →
          SameFullBranch (fullBranch d w s i ((w.2 s i).2 j))
            (fullBranch d w r k ((w.2 r k).2 l))
            (w.1.quantum s i).embed (w.1.quantum r k).embed

example (f : ℂ → Sph) (s : S07.LaunchState) (t : ℝ≥0)
    (h : ¬ (t : ℝ≥0∞) < s.branch.exploration.lifetime) :
    (unchartedLaunch f s).lengths t = none := by simp [unchartedLaunch, h]

end CriticalFK.S11
