import CriticalFK.P2119Defs

/-! P2119, the exact masses of the cells. P1920 proves them for whole charts (`H22.Whole`); its proof uses only: realized, each caller of the
chart has a terminal, the red root is used. Here this shorter condition is called `Good`; its form is that of `H22.Whole`, so that the text of
P1920, P1971, P1972 can be repeated. Lists are read to the length `seen`. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P2119
open I01 S03 S08 S48 P656 P659
open P1302 (callers entered readsTarget stepCaller codeOf CallerCode setTape chartCode childStep)
open P1596 (sideOf stepAddr sideRoot sideCallers theCode)
open P1920 (slotsOf freshAt)

/-- Realized chart of a code which is `Shut`. -/
def Good (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : Prop :=
  c.Realized x P m ∧ (True ∧ P1300.Linked (mosaicRequests c.key.requests)) ∧
    ((∀ a ∈ callers c, ∃ t, MosaicRequest.terminal a t ∈ mosaicRequests c.key.requests) ∧ True) ∧ True ∧ [0] ∈ callers c

theorem good_iff {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} : Good c P m x ↔ c.Realized x P m ∧ Shut c := by
  unfold Good Shut; tauto

variable (c : FiniteChartCode) (N : ℕ) (P : ℝ) (m : MosaicMarks) (x : PalmSample)

/-- `full` without the coin. -/
def fullN : H22.FullCode := (chartCode c x P m, (callers c).map (pool c N x))

def cls : Set PalmSample := {y | Good c P m y ∧ fullN c N P m y = fullN c N P m x}

def poolOf (a : S12.Address) : List ℕ := ((mosaicCaller x a).map fun d => slotsOf x.2.1 d (seen c N x a)).getD []

/-- `P1920.Shown` with the lists to the length `seen`. -/
def Shown {k : ℕ} (z : FiniteSample k) (r : FanCaller (ST1.representative z.1.1)) (a : S12.Address) : Prop :=
  ∃ d, stepCaller z r (stepAddr x a) = some d ∧
    codeOf z d (theCode c x P m a).steps.length (entered c x a) (decide ((a,0) ∈ c.key.marks)) (decide (readsTarget c a)) =
      theCode c x P m a ∧
    d.fresh = freshAt x a ∧ (freshAt x a = true → slotsOf z d (seen c N x a) = poolOf c N x a)

def sideEvent (s : Bool) : Set FanInput :=
  {v | ∃ J, joinedDisk v.1.2 = some J ∧ ∀ a ∈ sideCallers c s, Shown c N P m x (seeded J v.2) (startCaller J v.2 none) a}

def SameTree (u : Seeds) : Prop :=
  ∃ D, embeddedCut (markedLoop x) = some (D false, D true) ∧
    ∀ a ∈ callers c, Shown c N P m x (setTape x u).2.1 (sideRoot (setTape x u) D (sideOf a)) a

theorem poolLen_le_seen {c : FiniteChartCode} {N : ℕ} {x : PalmSample} {a : S12.Address} : H22.poolLen c x a ≤ seen c N x a := le_max_left _ _

end CriticalFK.P2119
