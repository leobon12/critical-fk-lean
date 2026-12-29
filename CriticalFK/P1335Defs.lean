import CriticalFK.P1343Limit
import CriticalFK.P1681Prob
import CriticalFK.P1177Plan
import CriticalFK.P881Plan

/-! P1335: the prefix discrepancy of the ring of a slice, and the two readings of loops on which the plan rests. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1335
open I01

/-- Runs of the ring which request `r` names, for the rank `k`. -/
def ringRuns (x : PalmSample) (P : ℝ) (r : MosaicRequest) (k : ℕ) : List ℕ :=
  match r with
  | .face a ε | .chunk a ε _ _ => ((mosaicJump x a P ε true k).map fun e => P1311.runsOf e.2.step).getD []
  | _ => []

/-- Number of outer bases of the ring of a request. -/
def ringSize (x : PalmSample) (P : ℝ) (r : MosaicRequest) (k : ℕ) : ℕ :=
  match r with
  | .central _ _ => palmBlue x
  | _ => (ringRuns x P r k).length

/-- Inner minus outer number of bases in the part of the ring below the outer number `o`. -/
def disc (x : PalmSample) (P : ℝ) (r : MosaicRequest) (k o : ℕ) : ℤ :=
  match r with
  | .central _ _ => (P965.innerBefore (centralPanel x) o : ℤ) - o
  | _ => (((ringRuns x P r k).take o).sum : ℤ) - o

/-- The two cuts of a slice. -/
def cuts : MosaicRequest → MosaicTime × MosaicTime
  | .chunk _ _ t u | .central t u => (t, u)
  | _ => (.start, .stop)

/-- The outer number at a cut. -/
def cutAt (x : PalmSample) (P : ℝ) (m : MosaicMarks) (r : MosaicRequest) (k : ℕ) (t : MosaicTime) : ℕ :=
  ⌊(ringSize x P r k : ℝ) * mosaicTime m t⌋₊

/-- No level is taken often by the prefix discrepancies of the central ring and of the rings of all callers. -/
def Thin (d : ℝ) (x : PalmSample) : Prop :=
  (∀ c : ℤ, (((Finset.range (palmBlue x + 1)).filter fun o => (P965.innerBefore (centralPanel x) o : ℤ) - o = c).card : ℝ) < d) ∧
  ∀ a, ∀ e ∈ mosaicTrace x a, ∀ side runs, e.step = .face side runs → ∀ c : ℤ,
    (((Finset.range (runs.length + 1)).filter fun o => ((runs.take o).sum : ℤ) - o = c).card : ℝ) < d

/-- The loops of the finite sphere. -/
abbrev Loop (x : PalmSample) := ST1.Interface (P1177.sphere x).1.val (P1177.sphere x).2

def center (x : PalmSample) : Loop x := (markedLoop x).loop
def blue (x : PalmSample) (L : Loop x) : ℕ := S03.bluePerimeter (P1177.sphere x) L
def red (x : PalmSample) (L : Loop x) : ℕ := S03.redPerimeter (P1177.sphere x) L

end CriticalFK.P1335
