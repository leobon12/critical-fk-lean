import CriticalFK.H22Sum
import CriticalFK.P1596
import CriticalFK.P1595Final

/-! P1920: the code law `H22.ClassLaw` for charts which also use the red disk, and the words in which
its three pieces are said: what a disk with a tape shows of a chart, and one tree of callers with its target lists. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1920
open I01 S03 S08 S48 P659
open P1302 (callers entered readsTarget stepCaller codeOf CallerCode)
open P1596 (sideOf stepAddr sideRoot sideCallers theCode)

/-- `H22.ClassLaw` with the missing clause: the chart uses the red root. -/
def ClassLaw (z : ℝ → ℝ) : Prop := ∀ c : FiniteChartCode, c.Separable → [0] ∈ callers c → ∀ P : ℝ, 1 < P → ∀ m x,
  H22.Whole c P m x → NullMeasurableSet (H22.cls c P m x) (pairLaw P) ∧
  (H22.Live c P m x → pairLaw P (H22.cls c P m x) = ENNReal.ofReal (z P) * H22.fullMass c P m x)

/-- The first n entries of the list of a caller, as slots of the rim of its birth. -/
def slotsOf {k : ℕ} (z : FiniteSample k) (d : FanCaller (ST1.representative z.1.1)) (n : ℕ) : List ℕ :=
  (List.range n).map fun j => ((d.targetAt z j).map d.originalRim.idxOf).getD 0

variable (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample)

def freshAt (a : S12.Address) : Bool := ((mosaicCaller x a).map (·.fresh)).getD false

/-- The entries of the list of the caller a which the chart x shows. -/
def poolOf (a : S12.Address) : List ℕ :=
  ((mosaicCaller x a).map fun d => slotsOf x.2.1 d (H22.poolLen c x a)).getD []

/-- Below the root caller r of the map z there is at the place of a the same as in the chart x. -/
def Shown {k : ℕ} (z : FiniteSample k) (r : FanCaller (ST1.representative z.1.1)) (a : S12.Address) : Prop :=
  ∃ d, stepCaller z r (stepAddr x a) = some d ∧
    codeOf z d (theCode c x P m a).steps.length (entered c x a) (decide ((a,0) ∈ c.key.marks)) (decide (readsTarget c a)) =
      theCode c x P m a ∧
    d.fresh = freshAt x a ∧ (freshAt x a = true → slotsOf z d (H22.poolLen c x a) = poolOf c x a)

/-- The disks with a tape which show the side s of the chart x. -/
def sideEvent (s : Bool) : Set FanInput :=
  {v | ∃ J, joinedDisk v.1.2 = some J ∧ ∀ a ∈ sideCallers c s, Shown c P m x (seeded J v.2) (startCaller J v.2 none) a}

/-- With the tape u the map of x shows the same. -/
def SameTree (u : Seeds) : Prop :=
  ∃ D, embeddedCut (markedLoop x) = some (D false, D true) ∧
    ∀ a ∈ callers c, Shown c P m x (P1302.setTape x u).2.1 (sideRoot (P1302.setTape x u) D (sideOf a)) a

/-- Both sides of the cut of x look like the capped disks of the code e with the tapes U. -/
def SideMatch (x : PalmSample) (e : P191.CutCode) (U : Bool → Seeds) : Prop :=
  ∃ D : Bool → EmbeddedDisk (ST1.representative x.2.1.1.1), embeddedCut (markedLoop x) = some (D false, D true) ∧
    (∀ s, (D s).filling = codeDisk e s ∧ Function.Injective (D s).dart ∧ Located (D s)) ∧
    ∀ s, 0 < (codeDisk e s).1 → ∃ J, joinedDisk (codeDisk e s).2 = some J ∧
      ∃ (S : Across x.2.1 (seeded J (U s))) (twist : Bool), Marked S twist ∧ DiskRel S.rel (D s) J.interior ∧
        J.interior.blue = (twist ^^ (D s).blue)

/-- One tree of callers in a disk with a tape: codes o, births φ, shown entries π of the lists. -/
def treeSet (A : Finset (List ℕ)) (En : List ℕ → List ℕ) (L : List ℕ → ℕ) (src tgt φ : List ℕ → Bool)
    (o : List ℕ → CallerCode) (π : List ℕ → List ℕ) : Set FanInput :=
  {v | ∃ J, joinedDisk v.1.2 = some J ∧ ∀ a ∈ A, ∃ d, stepCaller (seeded J v.2) (startCaller J v.2 none) a = some d ∧
    codeOf (seeded J v.2) d (L a) (En a) (src a) (tgt a) = o a ∧ d.fresh = φ a ∧
    (φ a = true → slotsOf (seeded J v.2) d (π a).length = π a)}

/-- The weight of one caller: recorded source, body, and the shown entries of its own list. -/
def nodeMass (src φ : Bool) (o : CallerCode) (l : List ℕ) : ℝ≥0∞ :=
  (if src = true ∧ φ = true then (o.size : ℝ≥0∞)⁻¹ else 1) * P1595.bodyMass o *
    if φ = true then ((o.size : ℝ≥0∞)⁻¹) ^ l.length else 1

end CriticalFK.P1920
