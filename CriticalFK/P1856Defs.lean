import CriticalFK.P1856Repair
import CriticalFK.P595Squeeze
import CriticalFK.P1625Defs
import CriticalFK.P1621Pairs

/-! P1856, notions of the plan. A `Scene` is a finite map with a drawing, marks and one block of a chart. All that the reading of Lemma 7.20
sees of it is `Scene.data` (number of the local type, raw block) and the tapes. A `Case` is one surface with one chart, seen in one chart of the
sphere through one map w ↦ z + a w; its scenes of all sizes are `Case.scene`. The plan: the raw block and the places tell where every
flag of the block lies (`Locates`); two scenes with the same data and the same places are the same picture near K (`Alike`); then the
costs of all tests near K agree up to a small change of the buffers. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1856
open I01

/-! ### Raw blocks without types -/

/-- Words of the sweeps, runs of the ring slices with their numbers, rows, terminal disks. -/
abbrev Flat := List (List (S08.RawMove × StepDecoration)) × List (ℕ × List ℕ) × List ℤ × List S13.TaggedDisk

def flat {c : FiniteChartCode} {b : Fin c.blocks} (A : BlockAtom c b) : Flat :=
  (List.ofFn fun i => List.ofFn (A.1.1.1.2 i),List.ofFn fun i => (A.1.1.2.1 i,A.1.1.2.2 i),List.ofFn A.1.2,List.ofFn A.2)

/-- What a reading sees of a block: number of the local type, raw block. -/
abbrev Data := ℕ × Flat

/-- Sides of a slice of the central ring: first the outer base at which it begins, then all others in the order of the ring. The raw block does not show how many inner bases stand before the first outer one. -/
def headSides {x : PalmSample} (p : MosaicPiece x) : List (S03.TutteSide (ST1.representative x.2.1.1.1)) :=
  let r := p.panel
  let I := (List.finRange r.length).filter fun i => p.outerStart ≤ r.baseIndex i ∧ r.baseIndex i < p.outerStop
  let q := fun i => decide (r.outerBase i = true ∧ r.baseIndex i = p.outerStart)
  ((I.filter q ++ I.filter fun i => !q i).filterMap r.flag).map Sum.inl

/-- Sides of a piece in the order of the RAW BLOCK: a terminal disk is rooted at its active slot, a slice of the central ring begins
with its first outer base. -/
def rawSides {x : PalmSample} (p : MosaicPiece x) : List (S03.TutteSide (ST1.representative x.2.1.1.1)) :=
  match p.request with
  | .terminal _ _ => (p.terminalCell.map (·.sides)).getD []
  | .central _ _ => headSides p
  | _ => p.sides

theorem raw_central {x : PalmSample} {p : MosaicPiece x} {t u} (h : p.request = .central t u) : (rawSides p).Perm (p.panel.sides p.outerStart p.outerStop) := by
  have h2 : rawSides p = headSides p := by simp only [rawSides, h]
  rw [h2]
  exact ((List.filter_append_perm _ _).filterMap _).map _

/-! ### Scenes -/

/-- A drawn map with marks, and one block of a chart. -/
structure Scene where
  code : FiniteChartCode
  block : Fin code.blocks
  real : ChartRealization

/-- A place in the raw block: piece, number of the Tutte side in the piece, half of the triangle. -/
abbrev Spot := ℕ × ℕ × Bool

/-- A raw place with a rational ball. -/
abbrev Entry := (ℕ × ℕ) × RationalBall

namespace Scene
variable (S S' : Scene)

abbrev map : ST1.Decorated (ST4.size S.real.sample.1) := ST1.representative S.real.sample.2.1.1.1

def piece (i : ℕ) : Option (MosaicPiece S.real.sample) := blockPiece S.code S.block S.real.sample S.real.scale S.real.marks i

/-- The flag at a place of the raw block; none, if there is no such side or if it is a base side. -/
def flag (a : Spot) : Option (ST1.Flag (ST4.size S.real.sample.1)) :=
  (((S.piece a.1).bind fun p => (rawSides p)[a.2.1]?).bind crossedFlag).map fun t => if a.2.2 then S03.seam S.map t else t

/-- The drawn flag. -/
def tile (t : ST1.Flag (ST4.size S.real.sample.1)) : Set ST1.Sphere :=
  S.real.placement '' range (ST1.flagInclusion S.map.1.val t)

/-- The tile at a place of the raw block. -/
def spot (a : Spot) : Set ST1.Sphere := ((S.flag a).map S.tile).getD ∅

def Near (Z : Set ℂ) (a : Spot) : Prop := (S.spot a ∩ pt '' Z).Nonempty

/-- The map realizes the code, and the code is separable. -/
def Fit : Prop := (S.code.Separable ∧ S.real.sample.2.2.2 = false) ∧ S.code.Realized S.real.sample S.real.scale S.real.marks

def data : Data := (localNumber ⟨S.code,S.block⟩,flat (actualBlockAtom S.code S.block S.real.sample S.real.scale S.real.marks))

/-- All tiles are small. -/
def Fine (η : ℝ) : Prop := ∀ t, ∀ p ∈ S.tile t, ∀ q ∈ S.tile t, dist p q ≤ η

/-- The block covers Z and holds every piece which comes near Z (`I01.BlockProtects` at one size). -/
def Covers (Z : Set ℂ) : Prop :=
  (∀ t, (S.tile t ∩ pt '' Z).Nonempty → range (ST1.flagInclusion S.map.1.val t) ⊆
    blockRegion S.code S.block S.real.sample S.real.scale S.real.marks) ∧
  ∀ i p, (finiteMosaicPieces S.real.sample S.real.scale S.code.key.requests S.real.marks)[i]? = some p →
    (S.real.placement '' (p.cell ∪ p.star) ∩ pt '' Z).Nonempty → i ∈ S.code.groups.getD S.block.val []

/-- The list Λ is right, and it gives every place with the property Q which is drawn near Z, up to η. -/
def Located (η : ℝ) (Z : Set ℂ) (Q : ℕ → ℕ → Prop) (Λ : List Entry) : Prop :=
  (∀ e ∈ Λ, ∀ b, S.spot (e.1.1,e.1.2,b) ⊆ Metric.ball (rationalCenter e.2) e.2.2.2) ∧
  ∀ i n, Q i n → (∃ b, S.Near Z (i,n,b)) → ∃ e ∈ Λ, e.1 = (i,n) ∧ (e.2.2.2 : ℝ) ≤ η

/-- Cost of the test q with buffer number k: number of steps of a walk (`false`), extremal length (`true`). -/
def cost (e : Bool) (q k : ℕ) : ℝ≥0∞ := buffered univ S.real (Nat.pair q (Nat.pair k (if e then 1 else 0)))

/-- A scene which the reading cannot exclude: right data, fine tiles, Z covered, all places in the list. -/
structure Certified (η : ℝ) (Z : Set ℂ) (Λ : List Entry) (d : Data) : Prop where
  fit : S.Fit
  data : S.data = d
  fine : S.Fine η
  covers : S.Covers Z
  located : S.Located η Z (fun _ _ => True) Λ

/-- Near the place a the two scenes are glued in the same way: same flags, same neighbours. -/
def AlikeAt (a : Spot) : Prop :=
  (S.flag a).isSome = (S'.flag a).isSome ∧ ∀ c, (S.flag c).isSome = (S'.flag c).isSome ∧
    (S.flag a = S.flag c ↔ S'.flag a = S'.flag c) ∧
    ∀ i : Fin 3, ((S.flag a).map (ST1.across S.map.1.val i) = S.flag c ↔ (S'.flag a).map (ST1.across S'.map.1.val i) = S'.flag c)

/-- The two scenes are glued in the same way near Z. -/
def Alike (Z : Set ℂ) : Prop := ∀ a, S.Near Z a ∨ S'.Near Z a → S.AlikeAt S' a

/-- Near Z at most ε P places are glued differently. -/
def Few (ε : ℝ) (Z : Set ℂ) : Prop :=
  ({a | S.Near Z a ∧ ¬ S.AlikeAt S' a}.encard : ℝ≥0∞) ≤ ENNReal.ofReal (ε * S.real.scale)

/-- Same picture near Z up to δ. -/
structure Agree (δ : ℝ) (Z : Set ℂ) : Prop where
  fits : S.Fit ∧ S'.Fit
  fine : S.Fine δ ∧ S'.Fine δ
  covers : S.Covers Z ∧ S'.Covers Z
  alike : S.Alike S' Z
  close : ∀ a, S.Near Z a ∨ S'.Near Z a → ∀ p ∈ S.spot a, ∀ q ∈ S'.spot a, dist p q ≤ δ

/-- Number of flags of the loop through a flag. -/
def loopSize (t : ST1.Flag (ST4.size S.real.sample.1)) : ℕ∞ :=
  {u | (ST1.interfaceGraph S.map.1.val S.map.2).Reachable t u}.encard

/-- Two flags of different pieces next to each other, both on loops with at most δ P flags. -/
def LooseAt (δ : ℝ) (a : Spot) : Prop := ∃ (c : Spot) (i : Fin 3) (t u : _), c.1 ≠ a.1 ∧ S.flag a = some t ∧ S.flag c = some u ∧
  ST1.across S.map.1.val i t = u ∧ (S.loopSize t : ℝ≥0∞) ≤ ENNReal.ofReal (δ * S.real.scale) ∧
    (S.loopSize u : ℝ≥0∞) ≤ ENNReal.ofReal (δ * S.real.scale)

end Scene

/-! ### Surfaces -/

/-- One surface with all blocks, one chart of it, and a map w ↦ z + a w. -/
structure Case where
  kind : SurfaceKind
  Ω : Type
  [meas : MeasurableSpace Ω]
  x : RawSurfaceData Ω
  T : CostUnits
  F : LocalReaders
  L : BlockLimits Ω
  blocks : IsSurfaceBlocks kind x T F L
  g : ReadChart
  spatial : g ≠ .finite
  z : ℂ
  a : ℂ
  moves : a ≠ 0
  c : FiniteChartCode
  sep : c.Separable
  b : Fin c.blocks

attribute [instance] Case.meas

namespace Case
variable (C : Case)

/-- The map w ↦ z + a w on the sphere. -/
def move : ST1.Sphere ≃ₜ ST1.Sphere := (P1625.affine_homeo C.z C.moves).choose

theorem move_eq : ⇑C.move = P701.affineSphere C.z C.a := (P1625.affine_homeo C.z C.moves).choose_spec

/-- The drawing of the map of size number j: in the chart g, seen through w ↦ z + a w. -/
def drawing (j : ℕ) (ω : C.Ω) : ST1.FlagSphere (ST1.representative (C.x.primary.finite j ω).2.1.1.1).1.val ≃ₜ ST1.Sphere :=
  ((C.x.primary.placement ω j).trans (gaugeMap C.g (C.x.sphere ω).1)).trans C.move.symm

def scene (j : ℕ) (s : C.Ω × MosaicMarks) : Scene :=
  ⟨C.c,C.b,⟨C.x.primary.finite j s.1,C.x.primary.scale j,s.2,C.drawing j s.1⟩⟩

/-- What the reading sees in the limit. -/
def sight (s : C.Ω × MosaicMarks) : LocalSignature × BlockPayload :=
  (P1625.movedSignature C.z C.a (localSignature C.g C.x C.L C.c C.b s),(C.L.actual C.c C.b s).2)

/-- What the reading sees of the map of size number j. -/
def raw (j : ℕ) (s : C.Ω × MosaicMarks) : Data × BlockSeeds :=
  ((C.scene j s).data,actualBlockSeeds C.c C.b (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2)

/-- The block protects Z (seen through w ↦ z + a w). -/
def Protects (Z : Set ℂ) : Set (C.Ω × MosaicMarks) := {s | I01.BlockProtects C.g C.x C.c C.b ((fun w => C.z + C.a * w) '' Z) s}

abbrev law : Measure (C.Ω × MosaicMarks) := C.x.primary.law.prod mosaicMarkLaw

/-- The charts of this code with marks up to `bound`, at size number j. -/
abbrev stage (bound j : ℕ) : Measure (C.Ω × MosaicMarks) := C.law.restrict (finiteChartEvent C.x.primary C.c bound j)

/-- `P595.Secure` for the charts of this code with marks up to `bound`: up to a small mass V lies in a rectangle which can be seen at finite size
(sample reading, joint reading of the chart), and there `Bad j` has small mass for large j. -/
abbrev Secure (bound : ℕ) (V : Set (C.Ω × MosaicMarks)) (Bad : ℕ → Set (C.Ω × MosaicMarks)) : Prop :=
  P595.Secure C.law (finiteChartEvent C.x.primary C.c bound) (stableChartEvent C.x.primary C.c bound)
    (markedReading C.x C.T) (finiteJointAt C.x.primary C.F C.c) (limitJointAt C.x.primary C.L C.c) V Bad

/-- With large probability no scene with the data and the places of the actual scene violates Q against it. (Outer measure: nothing is
said about measurability.) -/
def Forces (Z : Set ℂ) (Q : Scene → Scene → Prop) : Prop :=
  ∀ bound : ℕ, ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ η : ℝ, 0 < η ∧ ∀ᶠ j in atTop, C.stage bound j {s | s ∈ C.Protects Z ∧ ∃ (Λ : List Entry) (S' : Scene),
    (C.scene j s).Certified η Z Λ (C.scene j s).data ∧ S'.Certified η Z Λ (C.scene j s).data ∧ ¬ Q (C.scene j s) S'} ≤ ε

end Case

/-- Z₁ is compact and lies inside the compact set Z. -/
def Inside (Z₁ Z : Set ℂ) : Prop := IsCompact Z₁ ∧ IsCompact Z ∧ Z₁ ⊆ interior Z

/-- The places with the property Q (which may depend on the hint h) can be found from signature and payload: there are countably many hints h,
a rule for each hint which reads the raw block with its tapes, and an event `see n h` in the limit; almost surely some hint is seen; and if h is seen,
then for large sizes the rule finds the places with the property Q h up to 1/(n+1). -/
def Locates (Q : ℕ → Scene → ℕ → ℕ → Prop) : Prop :=
  ∃ (see : ℕ → ℕ → Set (LocalSignature × BlockPayload)) (rule : ℕ → ℕ → Data × BlockSeeds → List Entry),
    (∀ n h, MeasurableSet (see n h)) ∧ (∀ n h, Measurable (rule n h)) ∧
    (∀ r : ℝ, 0 < r → ∀ n h σ u, (convertSignature r σ,convertPayload r u) ∈ see n h ↔ (σ,u) ∈ see n h) ∧
    ∀ (C : Case) (Z : Set ℂ), IsCompact Z →
      (∀ᵐ s ∂allChartMeasure C.x.primary C.c, s ∈ C.Protects Z → ∀ n, ∃ h, C.sight s ∈ see n h) ∧
      ∀ n h bound, C.Secure bound {s | s ∈ C.Protects Z ∧ C.sight s ∈ see n h}
        fun j => {s | ¬ (C.scene j s).Located (1 / (n + 1)) Z (Q h (C.scene j s)) (rule n h (C.raw j s))}

/-- On a chart which protects Z the scene fits, has small tiles and covers Z, for large sizes. -/
def Case.Settles (C : Case) : Prop := ∀ Z : Set ℂ, IsCompact Z → ∀ η : ℝ, 0 < η → ∀ bound,
  C.Secure bound (C.Protects Z) fun j =>
    {s | ¬ (s ∈ C.Protects Z ∧ (C.scene j s).Fit ∧ (C.scene j s).Fine η ∧ (C.scene j s).Covers Z)}

/-- Two scenes with the data and the places of the actual one are glued in the same way inside, except at few places. -/
def Case.Window (C : Case) : Prop := ∀ Z₁ Z : Set ℂ, Inside Z₁ Z → ∀ ε : ℝ, 0 < ε → C.Forces Z fun S S' => S.Few S' ε Z₁

/-- Two scenes with the data and the places of the actual one are glued in the same way inside. -/
def Case.Exact (C : Case) : Prop := ∀ Z₁ Z : Set ℂ, Inside Z₁ Z → C.Forces Z fun S S' => S.Alike S' Z₁

/-- Near Z₁ there are few contacts between different pieces where both flags lie on small loops. -/
def Case.Thin (C : Case) : Prop := ∀ Z : Set ℂ, IsCompact Z → ∀ (ε : ℝ) (bound : ℕ) (θ : ℝ≥0∞), 0 < ε → θ ≠ 0 → ∃ δ : ℝ, 0 < δ ∧
  ∀ᶠ j in atTop, C.stage bound j {s | s ∈ C.Protects Z ∧ ¬ ({a | (C.scene j s).Near Z a ∧ (C.scene j s).LooseAt δ a}.encard : ℝ≥0∞) ≤
    ENNReal.ofReal (ε * (C.scene j s).real.scale)} ≤ θ

/-- Same picture near Z, so nearly the same costs of the tests near Z (walks for e = false, extremal length for e = true). -/
def Transfers (e : Bool) : Prop := ∃ κ : ℝ, 1 ≤ κ ∧ ∀ (S S' : Scene) (δ : ℝ) (Z : Set ℂ) (q k k' : ℕ), 0 < δ → S.Agree S' δ Z →
  (∀ p, ∀ y ∈ (tests q k').confinement, dist p y ≤ κ * δ → p ∈ pt '' Z) → 1 / ((k : ℝ) + 1) + κ * δ ≤ 1 / ((k' : ℝ) + 1) →
    S'.cost e q k' ≤ S.cost e q k

/-- The side number n of the piece i of the block belongs to the disk number e of the block. -/
def InDisk (e : ℕ) (S : Scene) (i n : ℕ) : Prop :=
  ∃ D, actualBlockDisk S.code S.block S.real.sample S.real.scale S.real.marks e = some D ∧
    ∃ p, S.piece i = some p ∧ ∃ d, (rawSides p)[n]? = some (D.dart d)

/-- The side number n of the piece i lies on the ring of the step which cut off the disk number e. -/
def OnRing (e : ℕ) (S : Scene) (i n : ℕ) : Prop :=
  let d := blockDiskAt (actualBlockAtom S.code S.block S.real.sample S.real.scale S.real.marks) e
  d.2.1 = true ∧ ∃ p, S.piece i = some p ∧
    (∃ s, (compiledLayout S.code S.block).sweeps[d.2.2.1]? = some s ∧
      pieceWithSweep (finiteMosaicPieces S.real.sample S.real.scale S.code.key.requests S.real.marks) s = some p) ∧
    ∃ z v a, p.eventBefore d.2.2.2 = some z ∧ p.events[d.2.2.2]? = some v ∧
      a ∈ (facePanel S.real.sample.2.1 z v).sides 0 (facePanel S.real.sample.2.1 z v).outer ∧ (rawSides p)[n]? = some a

/-- The named steps on the critical disk and the critical sphere which typical facts on surfaces use. -/
def Base : Prop := S48.TreeExists ∧ S48.FanTheorem ∧ S02.T1_1 ∧ S02.CLE4SphereLaw ∧ S08.P5_9

end CriticalFK.P1856
