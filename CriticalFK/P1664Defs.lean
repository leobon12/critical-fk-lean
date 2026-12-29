import CriticalFK.P967Disks
import CriticalFK.P1302Tape
import CriticalFK.P1118Pieces
import CriticalFK.P1115
import CriticalFK.P660Fine
import CriticalFK.P657Final
import CriticalFK.P843

/-! P1664: a disk of the fan which is named by chronological rules. `walk` goes down along detached
disks, each chosen by a rule which reads the word of its caller; `spotAt` takes a detached disk of
the last caller, its survivor at a stopping rule, or its whole disk. No cost and no filling is read. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1664
open I01 S48

/-- A rule reads the word of a caller and gives a number of a step. -/
abbrev Rule := List F14.Step → Option ℕ

/-- The rule sees only the steps before its value, and these exist. -/
def Stops (f : Rule) : Prop :=
  ∀ w l, f w = some l → l ≤ w.length ∧
    ∀ w' : List F14.Step, l ≤ w'.length → w'.take l = w.take l → f w' = some l

section caller
variable {k : ℕ} (x : FiniteSample k)

/-- Down along detached disks, each named by a rule. -/
def walk : FanCaller (ST1.representative x.1.1) → List Rule → Option (FanCaller (ST1.representative x.1.1))
  | c, [] => some c
  | c, f :: fs => (f (callerSteps x c)).bind fun i => ((callerTrace x c)[i]?).bind fun e =>
      walk (detachedCaller x c e) fs

inductive Spot where
  | whole
  | kid (f : Rule)
  | front (f : Rule)

/-- A survivor after a stopping rule; a detached disk named by any rule; everything is allowed. -/
def Spot.Legal : Spot → Prop
  | .front f => Stops f
  | _ => True

/-- The disk of a caller at a spot. The survivor is rooted at its active slot. A fresh caller with
no step reads its own source there, so its disk is only taken as `whole`. -/
def spotAt (c : FanCaller (ST1.representative x.1.1)) : Spot → Option (EmbeddedDisk (ST1.representative x.1.1))
  | .whole => some c.disk
  | .kid f => (f (callerSteps x c)).bind fun i => ((callerTrace x c)[i]?).map (·.child)
  | .front f => (f (callerSteps x c)).bind fun l =>
      if l = 0 ∧ c.fresh = true then none else (P660.stateOf x c l).map (·.pointedDisk)

def found (c : FanCaller (ST1.representative x.1.1)) (fs : List Rule) (s : Spot) :
    Option (EmbeddedDisk (ST1.representative x.1.1)) := (walk x c fs).bind fun d => spotAt x d s
end caller

/-- The same in the freely mixed pair: `red` names the side; the rules may read the blue perimeter. -/
def palmFound (x : PalmSample) (red : Bool) (fs : ℕ → List Rule) (s : ℕ → Spot) :
    Option (EmbeddedDisk (ST1.representative x.2.1.1.1)) :=
  (embeddedCut (markedLoop x)).bind fun pair =>
    found x.2.1 (freshCaller x.2.1 (if red then pair.2 else pair.1) true) (fs (palmBlue x)) (s (palmBlue x))

/-- Masses of fillings which are critical given their perimeter (total mass at most 1). -/
def Spread (ν : S08.Filling → ℝ≥0∞) : Prop :=
  ∃ q : ℕ → ℝ≥0∞, ∑' n, q n ≤ 1 ∧ ∀ C : S08.Filling, 0 < C.1 → ν C ≤ q C.1 * P480.crit C.1 {C}

/-- The disk of a fan input at a spot below its root, for a start window `w`, has the filling `C`. -/
def fanHit (w : Option (ℕ × ℕ)) (fs : List Rule) (s : Spot) (C : S08.Filling) : Set FanInput :=
  {x | ∃ J, joinedDisk x.1.2 = some J ∧ ∃ D, found (seeded J x.2) (startCaller J x.2 w) fs s = some D ∧
    D.filling = C}

/-- **The survivor of the root caller.** -/
def RootSurvivor : Prop :=
  ∀ k, 0 < k → ∀ w, P657.ValidWindow k w → ∀ f, Stops f →
    Spread fun C => fanLaw k (fanHit w [] (.front f) C)

/-- **Every spot of the fan of one disk.** -/
def FanSpots : Prop :=
  ∀ k, 0 < k → ∀ w, P657.ValidWindow k w → ∀ (fs : List Rule) (s : Spot), s.Legal →
    Spread fun C => fanLaw k (fanHit w fs s C)

/-- **Every spot of the freely mixed pair.** -/
def PairSpots : Prop :=
  ∀ P : ℝ, 0 < P → ∀ (red : Bool) (fs : ℕ → List Rule) (s : ℕ → Spot), (∀ p, (s p).Legal) →
    Spread fun C => pairLaw P {x | ∃ D, palmFound x red fs s = some D ∧ D.filling = C}

/-- **The numbers inside of the disk are not read** when it is looked for. -/
def SpotBlind : Prop :=
  ∀ (x : PalmSample), x.2.2.2 = false → ∀ (red : Bool) (fs : ℕ → List Rule) (s : ℕ → Spot),
    (∀ p, (s p).Legal) → ∀ D, palmFound x red fs s = some D → P1118.Fit D ∧
      (0 < D.filling.1 → ∀ J, joinedDisk D.filling.2 = some J → ∀ u : Seeds,
        (∀ q ∉ range (P1118.diskIndex D J), u q = P562.palmTape x q) →
          palmFound (P1302.setTape x u) red fs s = some D)

end CriticalFK.P1664
