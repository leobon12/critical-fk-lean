import CriticalFK.I01DefsJoinedDisk
import CriticalFK.S08DefsConvergence
import CriticalFK.S09DefsPlacements
import Mathlib.Probability.ConditionalProbability

/-! S48: the coupling of ONE disk. Finite side: a critical
disk with a tape of independent uniform numbers, its exploration towards a uniform target, the pieces with
their dart injections. The boundary darts run counterclockwise around the disk, the root is slot 0. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S48
open F14

/-- Uniform numbers, one sequence for each address. Number 0 chooses the target, number `i+1` the side of step `i`. -/
abbrev Tape := List ℕ → ℕ → unitInterval

def tapeLaw : Measure Tape := Measure.infinitePi fun _ => Measure.infinitePi fun _ => volume

/-- The numbers of the piece `i`. -/
def childTape (τ : Tape) (i : ℕ) : Tape := fun v => τ (i :: v)

/-- A finite disk with its tape. -/
abbrev FDisk := S08.Filling × Tape

def finiteLaw (k : ℕ) : Measure FDisk :=
  ((S03.criticalDisk k).map (Sigma.mk k : S03.Disk k → S08.Filling)).prod tapeLaw

/-- The numbers of slots between root and target on the two sides: the target is uniform among the slots
`1, …, k-1`. Only meaningful for `2 ≤ k`. -/
def splitOf (k : ℕ) (u : unitInterval) : S08.SideLengths :=
  let m := min ⌊(u : ℝ) * ((k - 1 : ℕ) : ℝ)⌋₊ (k - 2)
  ⟨m, k - 2 - m⟩

/-- A disk with a map of its darts into the darts of `D`. -/
structure Piece (D : S08.Filling) where
  filling : S08.Filling
  dart : S03.DiskDart filling.2 → S03.DiskDart D.2

def wholePiece (D : S08.Filling) : Piece D := ⟨D, id⟩

def Piece.under {D : S08.Filling} (E : Piece D) (C : Piece E.filling) : Piece D :=
  ⟨C.filling, E.dart ∘ C.dart⟩

/-- `r` identifies `E` with `E₀` rooted at the slot `i`. -/
def IsReroot (E E₀ : S08.Filling) (i : ℕ) (r : S03.DiskDart E.2 ≃ S03.DiskDart E₀.2) : Prop :=
  E.1 = E₀.1 ∧ (∀ a, r (S03.diskFlip E.2 a) = S03.diskFlip E₀.2 (r a)) ∧
  (∀ a, r (S03.diskNext E.2 a) = S03.diskNext E₀.2 (r a)) ∧
  (∀ a, S03.diskCrossed E.2 a ↔ S03.diskCrossed E₀.2 (r a)) ∧
  ∀ m < E.1, (S03.boundaryDart E.2 m).map r = S03.boundaryDart E₀.2 ((m + i) % E₀.1)

/-- `e` identifies `D` with a disk assembled from pieces; `root` is the active edge. -/
def IsJoin (D : S08.Filling) {α : Type} (flip next : α → α) (crossed : α → Prop) (root : α)
    (e : α ≃ S03.DiskDart D.2) : Prop :=
  (∀ a, e (flip a) = S03.diskFlip D.2 (e a)) ∧ (∀ a, e (next a) = S03.diskNext D.2 (e a)) ∧
  (∀ a, crossed a ↔ S03.diskCrossed D.2 (e a)) ∧
  ∀ i < D.1, S03.boundaryDart D.2 i = some (e (next^[i] root))

/-- The new active slot of the survivor (perimeter `q`), page 71: the next old slot beyond the bridge, or the
end of the new slots at the unchanged side. -/
def newRoot (q : ℕ) : Step → ℕ
  | .bridge .left _ => 0
  | .bridge .right _ => q - 1
  | .face .left _ => 0
  | .face .right runs => (runs.length + q - 2) % q

/-- One step of the peeling in the map: `C` is the detached disk (a bridge) or the inside of the discovered
ring, `E` the survivor, rooted at its new active slot. -/
def Attach (D : S08.Filling) : Step → Piece D → Piece D → Prop
  | .bridge .left j, C, E => C.filling.1 = j ∧
      ∃ (E₀ : S08.Filling) (r : S03.DiskDart E.filling.2 ≃ S03.DiskDart E₀.2)
        (e : I01.BridgeDart C.filling.2 E₀.2 ≃ S03.DiskDart D.2),
        IsReroot E.filling E₀ (newRoot E₀.1 (.bridge .left j)) r ∧ C.filling.1 + E₀.1 + 2 = D.1 ∧
        IsJoin D (I01.bridgeFlip C.filling.2 E₀.2) (I01.bridgeNext C.filling.2 E₀.2)
          (I01.bridgeCrossed C.filling.2 E₀.2) (.inr false) e ∧
        (∀ a, C.dart a = e (.inl (.inl a))) ∧ ∀ a, E.dart a = e (.inl (.inr (r a)))
  | .bridge .right j, C, E => C.filling.1 = j ∧
      ∃ (E₀ : S08.Filling) (r : S03.DiskDart E.filling.2 ≃ S03.DiskDart E₀.2)
        (e : I01.BridgeDart E₀.2 C.filling.2 ≃ S03.DiskDart D.2),
        IsReroot E.filling E₀ (newRoot E₀.1 (.bridge .right j)) r ∧ E₀.1 + C.filling.1 + 2 = D.1 ∧
        IsJoin D (I01.bridgeFlip E₀.2 C.filling.2) (I01.bridgeNext E₀.2 C.filling.2)
          (I01.bridgeCrossed E₀.2 C.filling.2) (.inr false) e ∧
        (∀ a, C.dart a = e (.inl (.inr a))) ∧ ∀ a, E.dart a = e (.inl (.inl (r a)))
  | .face s runs, C, E => 0 < runs.length ∧ C.filling.1 = runs.sum ∧
      ∃ (E₀ : S08.Filling) (r : S03.DiskDart E.filling.2 ≃ S03.DiskDart E₀.2)
        (e : I01.FaceDart C.filling.2 E₀.2 (I01.runWord s runs).length ≃ S03.DiskDart D.2),
        IsReroot E.filling E₀ (newRoot E₀.1 (.face s runs)) r ∧ E₀.1 + 2 = D.1 + runs.length ∧
        IsJoin D (I01.faceFlip C.filling.2 E₀.2) (I01.faceNext C.filling.2 E₀.2 (I01.runWord s runs))
          (I01.faceCrossed C.filling.2 E₀.2) (.inl (.inr false)) e ∧
        (∀ a, C.dart a = e (.inl (.inl (.inl a)))) ∧ ∀ a, E.dart a = e (.inl (.inl (.inr (r a))))

/-- A run of the peeling in the map: the list of pieces is the list of the detached disks and ring insides in
order, followed by the survivor (the order of `S08.childPerimeters`). -/
inductive Run (D : S08.Filling) : Piece D → S08.SideLengths → List Step → List (Piece D) → Prop
  | stop (E : Piece D) (b : S08.SideLengths) (h : E.filling.1 = b.perimeter) : Run D E b [] [E]
  | step (T : Piece D) (b c : S08.SideLengths) (a : Step) (w : List Step) (l : List (Piece D))
      (C E : Piece T.filling) (hT : T.filling.1 = b.perimeter) (hc : S08.lengthStep b a = some c)
      (hC : C.filling.1 = a.child) (h : Attach T.filling a C E) (hr : Run D (T.under E) c w l) :
      Run D T b (a :: w) (T.under C :: l)

/-- The sides of the discovered rings are read from the tape. -/
def FairWord (τ : Tape) (w : List Step) : Prop :=
  ∀ (i : ℕ) (s : Side) (runs : List ℕ), w[i]? = some (.face s runs) →
    (s = .left ↔ ((τ [] (i + 1) : unitInterval) : ℝ) < 1 / 2)

/-- The exploration of a disk towards the target chosen by its tape, until no step is admissible. -/
def Explores (x : FDisk) (b : S08.SideLengths) (w : List Step) (l : List (Piece x.1)) : Prop :=
  2 ≤ x.1.1 ∧ b = splitOf x.1.1 (x.2 [] 0) ∧ Run x.1 (wholePiece x.1) b w l ∧ FairWord x.2 w ∧
  ∀ w' l', Run x.1 (wholePiece x.1) b w' l' → FairWord x.2 w' → w'.length ≤ w.length

/-- The piece number `i` with its own tape; a point if there is no such piece. -/
def kid (x : FDisk) (l : List (Piece x.1)) (i : ℕ) : FDisk :=
  (((l[i]?).map Piece.filling).getD ⟨0, S03.pointDisk⟩, childTape x.2 i)

/-- Split, word and all pieces, read from the exploration (trivial if there is none). -/
def record (x : FDisk) : S08.SideLengths × List Step × (ℕ → FDisk) :=
  if h : ∃ z : S08.SideLengths × List Step × List (Piece x.1), Explores x z.1 z.2.1 z.2.2
  then (h.choose.1, h.choose.2.1, kid x h.choose.2.2) else (⟨0, 0⟩, [], fun i => kid x [] i)

instance : MeasurableSpace S08.SideLengths := ⊤
instance : DiscreteMeasurableSpace S08.SideLengths := ⟨fun _ => trivial⟩
instance : MeasurableSpace (List Step) := ⊤
instance : DiscreteMeasurableSpace (List Step) := ⟨fun _ => trivial⟩

/-- The steps before the first missing one (empty if none is missing). -/
def stopWord (s : S08.PeelingSequence) : List Step :=
  if h : ∃ n, s n = none then (List.ofFn fun i : Fin (Nat.find h) => s i).reduceOption else []

/-- Uniform split, then the word of the peeling. -/
def wordLaw (k : ℕ) : Measure (S08.SideLengths × List Step) :=
  ((volume : Measure unitInterval).map (splitOf k)).bind fun b =>
    (S08.peelingSequenceLaw b).map fun s => (b, stopWord s)

/-- No step of `D` with side lengths `c` is admissible when the coin is `u`. -/
def Halts (c : S08.SideLengths) (D : S08.Filling) (u : unitInterval) : Prop :=
  ∀ (a : Step) (C E : Piece D), Attach D a C E →
    (∀ s runs, a = .face s runs → (s = .left ↔ (u : ℝ) < 1 / 2)) → S08.lengthStep c a = none

/-- The law of the last survivor at side lengths `c`: a critical disk conditioned on having no admissible step. -/
def haltLaw (c : S08.SideLengths) : Measure S08.Filling :=
  (ProbabilityTheory.cond (((S03.criticalDisk c.perimeter).map
      (Sigma.mk c.perimeter : S03.Disk c.perimeter → S08.Filling)).prod (volume : Measure unitInterval))
    {z | Halts c z.1 z.2}).map Prod.fst

/-- The law of the piece number `i` with its tape, given split and word: a fresh critical disk for a detached piece,
the conditioned one for the last survivor (number `q.2.length`), a point behind it. -/
def pieceLaw (q : S08.SideLengths × List Step) (i : ℕ) : Measure FDisk :=
  if i = q.2.length then (haltLaw ((S08.runLengths q.1 q.2).getD ⟨0, 0⟩)).prod tapeLaw
  else finiteLaw ((S08.childPerimeters q.1 q.2)[i]?.getD 0)

/-- A list as a sequence with absent steps at the end. -/
def asSequence (w : List Step) : S08.PeelingSequence := fun i => w[i]?

/-- Area unit at perimeter `k`: by `S03.L3_5` the areas have then in the limit the law `d(1,·)`, the area law
of the critical disk of length 1. Zero for `k ≤ 1`. -/
def areaUnit (k : ℕ) : ℝ := 8 / Real.pi ^ 2 * S03.v k

def finiteArea (x : FDisk) : ℝ := S03.diskVolume x.1.2 * areaUnit x.1.1

/-! The capped disk. -/

variable {D : S08.Filling}

abbrev capSample (J : I01.JoinedDisk D.1 D.2) : S09.FiniteSample := ⟨ST4.size J.index, J.sample⟩

abbrev Cap (J : I01.JoinedDisk D.1 D.2) := S09.Source (capSample J)

/-- The interface through the ring of the cap. -/
def capLoop (J : I01.JoinedDisk D.1 D.2) : S09.SourceLoop (capSample J) :=
  (ST1.interfaceGraph (ST1.representative J.sample.1).1.val
    (ST1.representative J.sample.1).2).connectedComponentMk J.anchor

/-- A point of a flag of the capped sphere. -/
def spot (J : I01.JoinedDisk D.1 D.2) (t : ST1.Flag (ST4.size J.index)) (p : ST1.Triangle) : Cap J :=
  ST1.flagInclusion (ST1.representative J.sample.1).1.val t p

/-- The red point outside the ring. -/
def redPoint (J : I01.JoinedDisk D.1 D.2) : Cap J := spot J J.anchor (ST1.triangleCorner 2)

/-- The closed part of the capped sphere which belongs to a dart of `D`: the flag of a crossed dart, the
initial vertex of an uncrossed one. -/
def dartCell (J : I01.JoinedDisk D.1 D.2) (a : S03.DiskDart D.2) : Set (Cap J) :=
  match J.darts.symm (.inl (.inl a)) with
  | .inl t => range (spot J t)
  | .inr q => {I01.sideOrigin (ST1.representative J.sample.1) (.inr q)}

/-- The number `i` ring link runs from the initial vertex of slot `i` to the red point; `none` for `i ≥ k`.
The two directions of the link are the two flags at it. -/
def ringFlag (J : I01.JoinedDisk D.1 D.2) (i : ℕ) (s : Bool) : Option (ST1.Flag (ST4.size J.index)) :=
  if h : i < D.1 + 0 then
    match J.darts.symm (.inr (⟨i, h⟩, s)) with | .inl t => some t | .inr _ => none
  else none

/-- The closed side of the seam which contains the disk (with half of the ring). -/
def capSide (J : I01.JoinedDisk D.1 D.2) : Set (Cap J) :=
  (connectedComponentIn (ST1.interfaceTrace (ST1.representative J.sample.1).1.val
    (ST1.representative J.sample.1).2 (capLoop J))ᶜ (redPoint J))ᶜ

/-- The initial vertex of a dart, as a vertex of the disk. -/
def dartVertex : (D : S08.Filling) → S03.DiskDart D.2 → S08.FillingVertex D
  | ⟨_, .inl _⟩, a => Fin.elim0 a
  | ⟨_, .inr T⟩, a => (ST1.vertexGraph (ST1.representative T.2.val).1.val).connectedComponentMk a

/-- The slot whose initial vertex is the vertex of an occurrence. Slots run counterclockwise from the root: the
left side from its tip down to the target (slot `left + 1`), then the right side up to its tip (slot 0). -/
def occSlot (c : S08.SideLengths) (o : Occurrence) : ℕ :=
  match o.side with
  | .left => c.left + 1 - o.height
  | .right => (c.left + 2 + o.height) % c.perimeter

/-- The dart `a` starts at the occurrence `o` of the frontier after `i` steps. -/
def OccAt (x : FDisk) (b : S08.SideLengths) (w : List Step) (i : ℕ) (o : Occurrence)
    (a : S03.DiskDart x.1.2) : Prop :=
  ∃ (c : S08.SideLengths) (l : List (Piece x.1)) (E : Piece x.1),
    S08.beforeLengths b (asSequence w) i = some c ∧ o.Valid c.left c.right ∧
    Run x.1 (wholePiece x.1) b (w.take i) l ∧ l.getLast? = some E ∧
    (S03.boundaryDart E.filling.2 (occSlot c o)).map E.dart = some a

example (D : S08.Filling) : (wholePiece D).dart = id := rfl
example : occSlot ⟨2, 3⟩ ⟨.left, 0⟩ = 3 ∧ occSlot ⟨2, 3⟩ ⟨.right, 3⟩ = 0 := by decide
example (w : List Step) : asSequence w w.length = none := by simp [asSequence]
example : (splitOf 2 0).perimeter = 2 := by simp [splitOf, S08.SideLengths.perimeter]
theorem splitOf_perimeter {k : ℕ} (hk : 2 ≤ k) (u : unitInterval) : (splitOf k u).perimeter = k := by
  simp only [splitOf, S08.SideLengths.perimeter]; omega
theorem run_length {D : S08.Filling} {T : Piece D} {b : S08.SideLengths} {w : List Step}
    {l : List (Piece D)} (h : Run D T b w l) : l.length = w.length + 1 := by
  induction h with
  | stop => rfl
  | step T b c a w l C E hT hc hC h hr ih => simp [ih]
/-- The pieces have the perimeters which `S08.finiteExplorationLaw` gives them. -/
theorem run_perimeters {D : S08.Filling} {T : Piece D} {b : S08.SideLengths} {w : List Step}
    {l : List (Piece D)} (h : Run D T b w l) :
    l.map (fun p => p.filling.1) = S08.childPerimeters b w := by
  induction h with
  | stop E b h => simp [S08.childPerimeters, h]
  | step T b c a w l C E hT hc hC h hr ih => simp [S08.childPerimeters, hc, ih, hC, Piece.under]

end CriticalFK.S48
