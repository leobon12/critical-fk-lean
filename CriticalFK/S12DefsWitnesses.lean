import CriticalFK.S12DefsCoding
import CriticalFK.S12DefsReadouts

/-! Small compiled definition tests. Empty interfaces are data witnesses,
not claims that an empty experiment satisfies the positive-pair propositions. -/
noncomputable section
open MeasureTheory Set CriticalFK.F07
open scoped ENNReal NNReal Classical
namespace CriticalFK.S12

def emptyProgram : ProjectionProgram 0 0 0 (fun _ => 0) :=
  ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩

def emptyProjectionExperiment : ProjectionExperiment Unit where
  law := fun _ => 0
  d := fun _ => 0
  r := fun _ => 0
  patches := fun _ => 0
  dim := fun _ _ => 0
  firstRows := fun _ _ => 0
  firstProjection := fun _ _ => Fin.elim0
  program := fun _ _ => emptyProgram
  history := fun _ _ => emptyMosaic
  arcs := fun _ _ => Fin.elim0
  generic := fun _ _ => ∅
  slotCount := fun _ _ _ => 0
  slots := fun _ _ _ => Fin.elim0

def emptyPrimaryExperiment : PrimaryExperiment Unit Unit where
  law := 0
  tree := fun _ => emptyPrimary
  scheduledTree := fun _ _ => emptyPrimary
  finiteTree := fun _ _ => emptyPrimary
  perimeterScale := fun _ => 1
  triangleUnit := fun _ => 0
  target := fun _ _ _ => 0
  ordinary := fun _ _ => ∅
  route := fun _ _ _ _ => GMCTilings.stepPath 1 (fun _ => 0)
  birth := fun _ _ => 0
  perimeter := fun _ _ => 0
  positive := fun _ _ => false
  inherited := fun _ _ => none
  source := fun _ _ => none
  pool := fun _ _ => 0
  birthPast := fun _ => ⊥
  area := fun _ _ => 0
  triangles := fun _ _ _ => 0
  cell := fun _ _ => ∅
  remaining := fun _ _ => ∅
  finiteRead := fun _ _ _ => 0
  limitRead := fun _ _ => 0
  survival := fun _ => ∅
  cylinderAddress := fun _ _ => []
  cylinderHorizon := fun _ _ => 1

def emptyRetention : Retention 0 Unit :=
  ⟨fun _ => ∅, fun _ => ∅, fun _ => none, fun _ => 0, fun _ => 0, fun _ => false⟩

def emptyRetentionExperiment : RetentionExperiment Unit Unit Unit 0 :=
  ⟨0, fun _ _ => 0, fun _ _ _ => emptyMosaic,
    fun _ _ _ => emptyRetention, fun _ _ => ∅, fun _ => ∅⟩

def emptyReadoutExperiment : LocalReadoutExperiment Unit Unit Unit Unit Unit 0 0 0 (fun _ => 0) :=
  ⟨0, fun _ => 0, fun _ => emptyProgram, fun _ => (), fun _ => 0, fun _ => 0,
    fun _ => 1, fun _ => (), fun _ => (), ∅, fun _ => Fin.elim0, fun _ _ => 0,
    fun _ => Fin.elim0, ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩⟩

example : Nonempty (PrimaryExperiment Unit Unit) := ⟨emptyPrimaryExperiment⟩
example : Nonempty (ProjectionExperiment Unit) := ⟨emptyProjectionExperiment⟩
example : Nonempty (RetentionExperiment Unit Unit Unit 0) := ⟨emptyRetentionExperiment⟩
example : Nonempty (LocalReadoutExperiment Unit Unit Unit Unit Unit 0 0 0 (fun _ => 0)) :=
  ⟨emptyReadoutExperiment⟩

def fullCover (n : ℕ+) (X : Type*) : PieceCover n X :=
  ⟨1, fun _ => univ, fun _ => univ⟩

example (n : ℕ+) (X : Type*) (image : ST1.Flag n → ST1.Triangle → Set X) :
    (fullCover n X).AllLifts image :=
  ⟨fun _ => ⟨(0 : Fin 1), Set.mem_univ _⟩, fun _ _ _ _ => Set.subset_univ _⟩

example (w : IntVec 1) : weightedCount [(1, 0), (-1, 0)] w = 0 := by
  simp [weightedCount]

example : emptyRetention.Complete ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩ :=
  ⟨fun _ b => Fin.elim0 b, fun _ b => Fin.elim0 b⟩

/-- Executable integer-affine compiler sanity check, including signed constants. -/
theorem compile_eval {d r : ℕ} (a : SlotExpression d r) (Y : IntVec d) (e : IntVec r) :
    a.compile.eval Y e = a.eval Y e := by
  induction a with
  | first i => simp [SlotExpression.compile, IntegerRow.eval, SlotExpression.eval]
  | discrepancy i => simp [SlotExpression.compile, IntegerRow.eval, SlotExpression.eval]
  | unit z => simp [SlotExpression.compile, IntegerRow.eval, SlotExpression.eval]
  | add a b ha hb =>
    simp only [IntegerRow.eval] at ha hb
    simp [SlotExpression.compile, IntegerRow.eval, SlotExpression.eval]
    omega
  | neg a ha =>
    simp only [IntegerRow.eval] at ha
    simp [SlotExpression.compile, IntegerRow.eval, SlotExpression.eval]
    omega

example : minimumTest (IntegerRow.zero 0 0) false 0 0 0 0 := by
  simp [minimumTest, IntegerRow.zero, IntegerRow.eval]
example : ¬ minimumTest (IntegerRow.zero 0 0) true 0 0 0 0 := by
  simp [minimumTest, IntegerRow.zero, IntegerRow.eval]

end CriticalFK.S12
