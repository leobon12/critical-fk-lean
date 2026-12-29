import CriticalFK.P579PlanDefs

/-! P579, objects of the plan for Lemma 10.16, second part (pp. 193--196): how the retained flags
of ONE ordinary sample lie in a completion of its record. `Listed` are the names which a record
shows; `Carried` is the partial isomorphism with the two sets where the omitted data are. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P579
open I01

/-- The name occurs in the record: the clause of `S20.EncodedBy`. -/
def Listed (R : PassageRecord) (x : ℕ) : Prop :=
  (∃ m ∈ R.before.moves ++ R.after.moves ++ (R.helper.map S20.RawBlock.moves).getD [], x ∈ m.slots) ∨
  (∃ xs ∈ R.directIntervals, x ∈ xs) ∨
  ∃ a b, R.seam = some (a, b) ∧
    (x ∈ a.outerSlots ∨ x ∈ a.innerSlots ∨ x ∈ b.outerSlots ∨ x ∈ b.innerSlots)

section Quiet
variable {n : ℕ+} {M : ST1.Decorated n} (red : Bool) (D : EmbeddedDisk M)
  (A : Set (ST1.FlagSphere M.1.val))

/-- The flags of the disk which do not meet `A`. -/
def quietFlags : Set (ST1.Flag n) :=
  {t | t ∈ D.flags ∧ Disjoint (range (ST1.flagInclusion M.1.val t)) A}

/-- The primal edges in the disk which do not meet `A`; for a red rim their halves. -/
def quietDarts : Set (ST1.Dart n) := {d | part M red d ⊆ D.cell ∧ Disjoint (part M red d) A}

/-- The sides of a red disk which do not meet `A`: a red bridge lies in no flag and in no primal
edge of the disk. (A blue one is a primal edge.) -/
def quietSides : Set (ST1.FlagSphere M.1.val) :=
  bif red then ⋃ (a : S03.DiskDart D.filling.2) (_ : Disjoint (tutteSideTrace M (D.dart a)) A),
    tutteSideTrace M (D.dart a) else ∅

/-- Everything which is certainly retained. -/
def quiet : Set (ST1.FlagSphere M.1.val) :=
  (⋃ t ∈ quietFlags D A, range (ST1.flagInclusion M.1.val t)) ∪
    (⋃ d ∈ quietDarts red D A, part M red d) ∪ quietSides red D A

end Quiet

abbrev JMap {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D) : ST1.Decorated (ST4.size J.index) :=
  ST1.representative J.sample.1
abbrev JSphere {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D) : Type :=
  ST1.FlagSphere (JMap J).1.val

section Tips
variable (red : Bool) (e : PassageCase) (r P : ℝ) (y : TargetedSample) (J : JoinedDisk y.main.1 y.main.2)

/-- Near and far set of the ordinary sample, and what is certainly retained. -/
def nearY : Set (JSphere J) := S20.nearSet (passagePieces red e r P y J)
def farY : Set (JSphere J) := S20.farSet (passagePieces red e r P y J)
def quietY : Set (JSphere J) := quiet red (Coloured.interiorAt red J) (nearY red e r P y J ∪ farY red e r P y J)
def quietDartsY : Set (ST1.Dart (ST4.size J.index)) :=
  quietDarts red (Coloured.interiorAt red J) (nearY red e r P y J ∪ farY red e r P y J)

/-- The tip of the ordinary sample at time `k`. -/
def tipAt (k : ℕ) : JSphere J := ((drawnMain red y J).state k).tip

/-- The tip is far at both outer cuts and near at both inner cuts. -/
def TipEnds : Prop :=
  outerCut e r false ≤ y.base ∧
  innerCut e r ≤ outerCut e r false ∧ innerCut e r ≤ outerCut e r true ∧
  tipAt red y J (y.base - outerCut e r false) ∈ farY red e r P y J ∧
  tipAt red y J (y.base - innerCut e r) ∈ nearY red e r P y J ∧
  tipAt red y J (y.base + innerCut e r) ∈ nearY red e r P y J ∧
  tipAt red y J (y.base + outerCut e r true) ∈ farY red e r P y J

variable {d : ℕ} (a : Fin d) (z : BalancedCompletion red d)
  (φ : JSphere J → JSphere z.joined) (σ : ST1.Dart (ST4.size J.index) →
    ST1.Dart (ST4.size z.joined.index)) (N F : Set (JSphere z.joined))

/-- Two sets have the same place: both retained and related by `φ`, or both on the omitted
near side, or both on the omitted far side. -/
def SamePlace (S : Set (JSphere J)) (S' : Set (JSphere z.joined)) : Prop :=
  (S ⊆ quietY red e r P y J ∧ S' = φ '' S) ∨
  (S ⊆ starHull (Coloured.interiorAt red J) (nearY red e r P y J) ∧ S' ⊆ N) ∨
  (S ⊆ starHull (Coloured.interiorAt red J) (farY red e r P y J) ∧ S' ⊆ F)

/-- The retained flags of `y` lie in the completion `z`; the rest of the disk of `z` is the union
of two disjoint closed sets, `N` with the omitted near data and `F` with the omitted far data. -/
structure Carried : Prop where
  cont : ContinuousOn φ (quietY red e r P y J)
  inj : InjOn φ (quietY red e r P y J)
  cell : MapsTo φ (quietY red e r P y J) (Coloured.interiorAt red z.joined).cell
  flag : ∀ t ∈ quietFlags (Coloured.interiorAt red J) (nearY red e r P y J ∪ farY red e r P y J),
    ∃ t' ∈ (Coloured.interiorAt red z.joined).flags, ∀ p, φ (ST1.flagInclusion _ t p) = ST1.flagInclusion _ t' p
  edge : ∀ d ∈ quietDartsY red e r P y J, ∀ p, ST1.barycentric p 2 = 0 →
    φ (ST1.flagInclusion _ (d,false) p) = ST1.flagInclusion _ (σ d,false) p
  flip : ∀ d ∈ quietDartsY red e r P y J, σ (ST1.edgeFlip _ d) = ST1.edgeFlip _ (σ d)
  dart : InjOn σ (quietDartsY red e r P y J)
  closed : IsClosed N ∧ IsClosed F ∧ Disjoint N F
  cover : N ∪ φ '' quietY red e r P y J ∪ F = (Coloured.interiorAt red z.joined).cell
  near : ∀ x ∈ quietY red e r P y J, φ x ∈ N → x ∈ starHull (Coloured.interiorAt red J) (nearY red e r P y J)
  far : ∀ x ∈ quietY red e r P y J, φ x ∈ F → x ∈ starHull (Coloured.interiorAt red J) (farY red e r P y J)
  room : outerCut e r false < completionBase a z ∧
    completionBase a z + outerCut e r true < z.1.1.main.word.length
  outer : ∀ u < z.1.1.main.word.length,
    (u < completionBase a z - outerCut e r false ∨ completionBase a z + outerCut e r true ≤ u) →
    ∀ v ∈ Icc (u : ℝ) (u+1), (finiteBalancedGeometry red z.1.1.main).trajectory v ∈ z.joined.place '' F
  gap : ∀ v ∈ Icc ((completionBase a z - innerCut e r : ℕ) : ℝ)
      ((completionBase a z + innerCut e r : ℕ) : ℝ),
    (finiteBalancedGeometry red z.1.1.main).trajectory v ∈ z.joined.place '' N
  before : ∀ i ≤ outerCut e r false, ∃ x', (finiteBalancedGeometry red z.1.1.main).trajectory
      ((completionBase a z - i : ℕ) : ℝ) = z.joined.place x' ∧
    SamePlace red e r P y J z φ N F {tipAt red y J (y.base - i)} {x'}
  after : ∀ i ≤ outerCut e r true, ∃ x', (finiteBalancedGeometry red z.1.1.main).trajectory
      ((completionBase a z + i : ℕ) : ℝ) = z.joined.place x' ∧
    SamePlace red e r P y J z φ N F {tipAt red y J (y.base + i)} {x'}
  rim : e.kind ≠ .initialWall →
    ∀ i < (Coloured.interiorAt red z.joined).filling.1, (Coloured.interiorAt red z.joined).slotTrace i ⊆ F
  /-- For an initial wall the rims agree on a window of slots, in the same order. -/
  wall : e.kind = .initialWall → ∃ lo lo' len : ℕ, 1 ≤ lo ∧ 1 ≤ lo' ∧
    lo + len < (Coloured.interiorAt red J).filling.1 ∧ lo' + len < (Coloured.interiorAt red z.joined).filling.1 ∧
    (∀ i < (Coloured.interiorAt red J).filling.1, (i ≤ lo ∨ lo + len ≤ i) →
      (Coloured.interiorAt red J).slotTrace i ⊆ farY red e r P y J) ∧
    (∀ i < (Coloured.interiorAt red z.joined).filling.1, (i ≤ lo' ∨ lo' + len ≤ i) →
      (Coloured.interiorAt red z.joined).slotTrace i ⊆ F) ∧
    ∀ k ≤ len, SamePlace red e r P y J z φ N F ((Coloured.interiorAt red J).slotTrace (lo+k))
      ((Coloured.interiorAt red z.joined).slotTrace (lo'+k))

end Tips

/-- The names, and all completions of the record of a buffered regular ordinary sample whose near
and far set are three stars apart. The two cases of `hasHelper` are proved separately. -/
def CarriedFor (helper : Bool) : Prop := ∃ N : IncidenceNames,
  ∀ (c : S20.ScaleParameters) (buffers : S19.Buffers) (s : ℕ → S20.LargeParameters)
    (e : PassageCase) (a : Fin c.moment) (level : ℕ → ℤ),
    buffers.Admissible → S20.AdmissibleSequence c s → e.Valid c.moment → e.hasHelper = helper →
    (∀ᶠ n in atTop, level n ∈ S20.logLevels c (s n)) →
    ∀ᶠ n in atTop, let r := levelTime c (s n) (level n)
      let P := levelPerimeter c (s n) (level n)
      ∀ y ∈ targetedBuffered e r P, let R := passageRecord e r P (targetedView e r y)
        RegularRecord e r P R → ∀ J, Coloured.joinedAt buffers.red y.main.2 = some J →
        Disjoint ((starHull (Coloured.interiorAt buffers.red J))^[3] (nearY buffers.red e r P y J)) (farY buffers.red e r P y J) →
        TipEnds buffers.red e r P y J ∧ ∃ x : ST1.Dart (ST4.size J.index) → ℕ,
          InjOn x (quietDartsY buffers.red e r P y J) ∧
          (∀ q ∈ quietDartsY buffers.red e r P y J, Listed (N.apply R) (x q)) ∧
          ∀ z : BalancedCompletion buffers.red c.moment,
            N.apply (passageRecord e r P (actualView e r a z.1)) = N.apply R →
            S20.Buffered e.regime r P (buffersOf e r P (testGrid c (s n)) (actualView e r a z.1))
              R.helper.isSome (decide (R.tags.transfer ≠ .none)) false →
            ∃ φ σ N F, Carried buffers.red e r P y J a z φ σ N F

end CriticalFK.P579
