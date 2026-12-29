import CriticalFK.S48StatementsFan
import CriticalFK.S48StatementsLevel
import CriticalFK.S09StatementsMass

/-! Interfaces for the fan induction. These definitions are obligations, not
assertions. In particular, a caller's rerooted filling is not identified with
the filling of the original chosen cap. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P658
open S48

abbrev Window := Option (ℕ × ℕ)

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
variable {T : TreeSpace Ω}

def SequenceLaw (Φ : FanSpace T Z) (k : ℕ → ℕ)
    (Q : Measure ((ℕ → FanInput) × Z)) : Prop :=
  IsProbabilityMeasure Q ∧
  (∀ n, Q.map (fun z => z.1 n) = fanLaw (k n)) ∧ Q.map Prod.snd = Φ.law

def Approaches (Φ : FanSpace T Z) (k : ℕ → ℕ) (w : ℕ → Window) : Prop :=
  Tendsto k atTop atTop ∧ ∀ n : ℕ, Fits Φ (1 / ((n : ℝ) + 1)) (k n) (w n)

/-- The clauses of CallerNear other than area and embedded-cell geometry.
This includes entry eligibility and rim positions, and the strengthened
PathNearLate with a common cutoff/change of time and the lifetime.
The unused source of a nonfresh caller is deliberately retained. -/
def Numbers (Φ : FanSpace T Z) (ε P : ℝ) {k : ℕ}
    (x : I01.FiniteSample k) (c : I01.FanCaller (ST1.representative x.1.1))
    (z : Z) (a : List ℕ) (withPath : Prop) : Prop :=
  |(c.disk.filling.1 : ℝ) / P - Φ.size z a| < ε ∧
  c.fresh = decide (Φ.Fresh z a) ∧ c.positive = Φ.positive z a ∧
  (a ≠ [] → I01.callerDirection x c = Φ.rightward z a) ∧
  |I01.sourceSeed x.2 c.disk.key - Φ.marks z a 0| < ε ∧
  (∀ j : ℕ, (j : ℝ) < 1 / ε →
    |I01.targetSeed x.2 c.poolKey j - Φ.marks z (Φ.rim z a).birth (j + 1)| < ε) ∧
  (∀ j : ℕ, (j : ℝ) < 1 / ε → EntryNear Φ ε x c z a j) ∧
  (withPath → PathNearLate ε c.disk.filling.1
    (callerSplit x c) (callerSteps x c) (Φ.path z a))

/-- An actual caller, after discarding finitely many terms, and its exploration
in the source-rooted filling. The maps to original Tutte darts are retained. -/
structure NodeData (X : ℕ → FanInput) (w : ℕ → Window) (a : List ℕ) where
  offset : ℕ
  level : LevelData
  cap : ∀ n, I01.JoinedDisk (X (n + offset)).1.1 (X (n + offset)).1.2
  chosen : ∀ n, I01.joinedDisk (X (n + offset)).1.2 = some (cap n)
  exact : ∀ n, (cap n).Exact
  caller : ∀ n, I01.FanCaller (ST1.representative (cap n).sample.1)
  reads : ∀ n, fanFrom (cap n) (X (n + offset)).2 (w (n + offset)) a = some (caller n)
  reroot : ∀ n, S03.DiskDart (level.x n).1.2 ≃ S03.DiskDart (caller n).disk.filling.2
  isReroot : ∀ n, IsReroot (level.x n).1 (caller n).disk.filling
    (caller n).sourceIndex (reroot n)
  split : ∀ n, level.split n = callerSplit (seeded (cap n) (X (n + offset)).2) (caller n)
  word : ∀ n, level.word n = callerSteps (seeded (cap n) (X (n + offset)).2) (caller n)
  trace : ∀ (n i : ℕ) (ev : I01.PeelEvent (ST1.representative (cap n).sample.1)),
    (I01.callerTrace (seeded (cap n) (X (n + offset)).2) (caller n))[i]? = some ev →
    ∃ P : Piece (level.x n).1, (level.pieces n)[i]? = some P ∧ P.filling = ev.child.filling ∧
      ∃ σ : S03.DiskDart P.filling.2 ≃ S03.DiskDart ev.child.filling.2,
        ∀ b, ev.child.dart (σ b) = (caller n).disk.dart (reroot n (P.dart b))

/-- Matched jumps are the actual size-ordered children, including their dart
embeddings. This assertion excludes a surviving terminal piece from a fixed
positive limiting rank; it does not discard that piece from LateSmall. -/
def Ranked (Φ : FanSpace T Z) (z : Z) {X : ℕ → FanInput} {w : ℕ → Window}
    {a : List ℕ} (A : NodeData X w a) : Prop :=
  ∀ i, ∀ᶠ n in atTop, ∃ c,
    fanFrom (A.cap n) (X (n + A.offset)).2 (w (n + A.offset)) (a ++ [i]) = some c ∧
    ∃ P : Piece (A.level.x n).1,
      (A.level.pieces n)[A.level.step (bySize (Φ.path z a) i) n]? = some P ∧
      P.filling = c.disk.filling ∧
      ∃ σ : S03.DiskDart P.filling.2 ≃ S03.DiskDart c.disk.filling.2,
        ∀ b, c.disk.dart (σ b) = (A.caller n).disk.dart (A.reroot n (P.dart b))

def NumberConvergence (Φ : FanSpace T Z) (X : ℕ → FanInput)
    (w : ℕ → Window) (z : Z) (d : ℕ) : Prop :=
  ∀ a : List ℕ, a.length ≤ d → ∀ ε > 0, ∀ᶠ n in atTop,
    ∃ J, I01.joinedDisk (X n).1.2 = some J ∧ ∃ c,
      fanFrom J (X n).2 (w n) a = some c ∧
      Numbers Φ ε (X n).1.1 (seeded J (X n).2) c z a (a.length < d)

def AreaConvergence (Φ : FanSpace T Z) (X : ℕ → FanInput)
    (w : ℕ → Window) (z : Z) (a : List ℕ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∃ J, I01.joinedDisk (X n).1.2 = some J ∧
    ∃ c, fanFrom J (X n).2 (w n) a = some c ∧
      |areaUnit (X n).1.1 * S03.diskVolume c.disk.filling.2 -
        Φ.size z a ^ 2 * (T.disk (Φ.node z a)).totalArea| < ε

/-- At the leaves only boundary frames and scalar masses are required.
The source-number comparison remains in NumberConvergence. -/
def LeafConvergence (Φ : FanSpace T Z) (X : ℕ → FanInput)
    (w : ℕ → Window) (z : Z) (d : ℕ) : Prop :=
  ∀ a : List ℕ, a.length = d → AreaConvergence Φ X w z a ∧
    ∀ ε > 0, ∀ᶠ n in atTop, ∃ J, I01.joinedDisk (X n).1.2 = some J ∧
      ∃ c, fanFrom J (X n).2 (w n) a = some c ∧
        ∃ F : Frame c.disk.filling, BoundaryNear ε F (Φ.rooted z a)

/-- The finite-address input to the deterministic gluing. No frame of the
parent and no nearness conclusion occurs here. -/
def Raw (Φ : FanSpace T Z) (X : ℕ → FanInput)
    (w : ℕ → Window) (z : Z) (d : ℕ) : Prop :=
  Tendsto (fun n => (X n).1.1) atTop atTop ∧
  NumberConvergence Φ X w z d ∧ LeafConvergence Φ X w z d ∧
  ∀ a : List ℕ, a.length < d → ∃ A : NodeData X w a,
    Level T (Φ.node z a) A.level ∧ LateSmall T (Φ.node z a) A.level ∧ Ranked Φ z A

/-- Pointwise regularity needed in gluing. It is an a.e. obligation on Z,
never an assertion on a product sigma-algebra of arbitrary chart functions. -/
def Regular (Φ : FanSpace T Z) (z : Z) : Prop :=
  (∀ a, StepGeometry (T.step (Φ.node z a))) ∧
  (∀ a i, T.disk (Φ.node z (a ++ [i])) = Φ.given z a i) ∧
  (∀ a, RegularDisk (Φ.rooted z a)) ∧
  (∀ a, 0 < Φ.size z a) ∧
  (∀ a j, 0 < Φ.marks z a j ∧ Φ.marks z a j < 1) ∧
  (∀ a, Function.Injective (bySize (Φ.path z a)) ∧
    (∀ i, (S07.jumpEnumeration (Φ.path z a) (bySize (Φ.path z a) i)).isSome) ∧
    ∀ j, (S07.jumpEnumeration (Φ.path z a) j).isSome → ∃ i, bySize (Φ.path z a) i = j)

def Refined (Φ : FanSpace T Z) (X : ℕ → FanInput)
    (w : ℕ → Window) (z : Z) (d : ℕ) : Prop :=
  Raw Φ X w z d ∧ Regular Φ z ∧
  (∀ a : List ℕ, a.length ≤ d → AreaConvergence Φ X w z a) ∧
  ∀ a : List ℕ, a.length < d → ∃ A : NodeData X w a,
    Level T (Φ.node z a) A.level ∧ LateSmall T (Φ.node z a) A.level ∧
      Ranked Φ z A ∧ Consistent T (Φ.node z a) A.level

end CriticalFK.P658
