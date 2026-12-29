import CriticalFK.S48StatementsStep
import CriticalFK.S44StatementsTexts
import CriticalFK.P157Couple
import CriticalFK.P191Couple
import CriticalFK.P475Next

/-! P650: the sample space and the step for `S48.StepExists`. A sample is a critical disk of length 1, the fraction of the
target, a zero-boundary field, and for each jump label a spare disk, a uniform variable, a spare field. The disk of a piece is
drawn once more inside of its class (`rs`), so that it has the law `S05.K 2 1` and not only the right class. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P650
open S44 (levelLaw cutConst)
open S07 (freshMarked CriticalBranch)
open S48 (StepData LoopDisk)

/-- Disk, fraction of the target, field. -/
abbrev Inp := S05.D × (ℝ × Fld dWin)
/-- For each label: spare disk, uniform variable, spare field. -/
abbrev Ext := ℕ → S05.D × (I × Fld dWin)
abbrev Smp := Inp × Ext

def inpLaw : Measure Inp := (S05.K 2 1).prod (P475.un.prod (levelLaw 0))
def extLaw : Measure Ext := Measure.infinitePi fun _ : ℕ => (S05.K 2 1).prod ((volume : Measure I).prod (levelLaw 0))
def law : Measure Smp := inpLaw.prod extLaw

/-- The branch of the sample. -/
def br (w : Smp) : CriticalBranch := S44.branchInField (freshMarked w.1.1 w.1.2.1) 0 w.1.2.2

def path (w : Smp) : S07.CornerPath := S07.branchPath (br w)

/-- The piece of the jump number `n`. -/
def pc (w : Smp) (n : ℕ) : Option (S05.PinchDisk S05.D) :=
  match S07.jumpEnumeration (path w) n with
  | none => none
  | some j => S07.jumpComponent (br w) j.1 j.2

/-- The disk of a piece, scaled to length 1. -/
def unit (c : S05.PinchDisk S05.D) : S05.D := (S08.scaleDisk ((c.perimeter ^ 2)⁻¹) c.disk.1, c.disk.2)

/-- `rs` draws a disk of length 1 again, given its class. -/
def IsResample (f : S05.D → I → S05.D) : Prop :=
  Measurable (Function.uncurry f) ∧
    (((S05.K 2 1).map (P107.root 2)).prod (volume : Measure I)).map (fun z => (f z.1 z.2, z.1)) =
      (S05.K 2 1).map fun d => (d, P107.root 2 d)

def rs : S05.D → I → S05.D := if h : ∃ f, IsResample f then h.choose else fun d _ => d

/-- A Borel version of the nested loops of a zero-boundary field. -/
def IsNest (F : Fld dWin → ST3.LoopCollection) : Prop :=
  Measurable F ∧ (levelLaw 0).map F = (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection) ∧
    ∀ᵐ h ∂levelLaw 0, S43.IsNestedReadout dWin 0 h (F h) ∧ (F h).IsSimpleDisjoint

def nst : Fld dWin → ST3.LoopCollection := if h : ∃ F, IsNest F then h.choose else fun _ => default

/-- The class of the piece `n`; for an unused label the class of the spare disk. -/
def rt (w : Smp) (n : ℕ) : S05.D := P107.root 2 (match pc w n with | none => (w.2 n).1 | some c => unit c)

/-- The disk of the piece `n`: a new disk of the class `rt w n`. -/
def dsk (w : Smp) (n : ℕ) : S05.D := rs (rt w n) (w.2 n).2.1

/-- The chart of the piece `n`, for the disk `dsk w n`. -/
def cht (w : Smp) (n : ℕ) : ℂ → ℂ :=
  match pc w n with
  | none => id
  | some c => c.chart ∘ P157.mv (unit c, dsk w n)

/-- The field in this chart, without its constant. -/
def fld (w : Smp) (n : ℕ) : Fld dWin :=
  match pc w n with
  | none => (w.2 n).2.2
  | some c => pullAdd dWin (cht w n) (fun _ => -cutConst 0 c) w.1.2.2

/-- A map as a closure map, 0 if it is not continuous. -/
def shutOf (f : ℂ → ℂ) : S07.ClosureMap :=
  if h : ContinuousOn f (Metric.closedBall 0 1) then ⟨fun z => f z, continuousOn_iff_continuous_domRestrict.1 h⟩ else 0

/-- The step. -/
def step (w : Smp) : StepData where
  disk := (w.1.1, nst w.1.2.2)
  branch := br w
  shut n := shutOf (cht w n)
  kids n := (dsk w n, nst (fld w n))

theorem step_path (w : Smp) : (step w).path = path w := rfl
theorem step_piece (w : Smp) (n : ℕ) : (step w).piece n = pc w n := rfl

theorem ext_shut {f : ℂ → ℂ} (h : ContinuousOn f (Metric.closedBall 0 1)) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    S48.ext (shutOf f) z = f z := by
  unfold S48.ext shutOf
  rw [dite_eq_left hz, dite_eq_left h]; rfl

theorem step_map {w : Smp} {n : ℕ} (h : ContinuousOn (cht w n) (Metric.closedBall 0 1)) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : (step w).map n z = cht w n z := ext_shut h hz

end CriticalFK.P650
