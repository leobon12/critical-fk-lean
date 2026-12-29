import CriticalFK.I01DefsFan

/-! The finite exploration reads the map and the tape, never the area marks. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P505
open I01

variable {k : ℕ} {M : ST1.F (ST4.size k)} (m l : ST1.MarkTriple (ST1.representative M).1.val)
  (u : Seeds)

theorem peelTrace_marks (fuel : ℕ) (z : PeelState (ST1.representative M)) :
    peelTrace (k := k) (⟨M,m⟩,u) fuel z = peelTrace (k := k) (⟨M,l⟩,u) fuel z := by
  induction fuel generalizing z with
  | zero => simp only [peelTrace]
  | succ fuel ih =>
    have h : nextPeel (k := k) (⟨M,m⟩,u) z = nextPeel (k := k) (⟨M,l⟩,u) z := rfl
    simp only [peelTrace]
    rw [h]
    cases nextPeel (k := k) (⟨M,l⟩,u) z with
    | none => rfl
    | some a => exact congrArg (List.cons a) (ih a.after)

theorem callerTrace_marks (c : FanCaller (ST1.representative M)) :
    callerTrace (k := k) (⟨M,m⟩,u) c = callerTrace (k := k) (⟨M,l⟩,u) c := by
  have h : c.target (k := k) (⟨M,m⟩,u) = c.target (k := k) (⟨M,l⟩,u) := rfl
  simp only [callerTrace]
  rw [h]
  cases c.target (k := k) (⟨M,l⟩,u) with
  | none => rfl
  | some t => exact peelTrace_marks m l u _ _

theorem terminalCaller_marks (c : FanCaller (ST1.representative M)) :
    terminalCaller (k := k) (⟨M,m⟩,u) c = terminalCaller (k := k) (⟨M,l⟩,u) c := by
  have h : c.target (k := k) (⟨M,m⟩,u) = c.target (k := k) (⟨M,l⟩,u) := rfl
  unfold terminalCaller
  rw [h, callerTrace_marks m l u c]

theorem callerChildren_marks (c : FanCaller (ST1.representative M)) :
    callerChildren (k := k) (⟨M,m⟩,u) c = callerChildren (k := k) (⟨M,l⟩,u) c := by
  have h : detachedCaller (k := k) (⟨M,m⟩,u) c = detachedCaller (k := k) (⟨M,l⟩,u) c := rfl
  unfold callerChildren
  rw [h, callerTrace_marks m l u c, terminalCaller_marks m l u c]

theorem descendCaller_marks (a : List ℕ) (c : FanCaller (ST1.representative M)) :
    descendCaller (k := k) (⟨M,m⟩,u) c a = descendCaller (k := k) (⟨M,l⟩,u) c a := by
  induction a generalizing c with
  | nil => simp only [descendCaller]
  | cons i a ih =>
    simp only [descendCaller]
    rw [callerChildren_marks m l u c]
    exact congrArg _ (funext ih)

theorem finiteCaller_marks (t : ST1.Flag (ST4.size k)) (a : List ℕ) :
    finiteCaller ⟨k,(⟨M,m⟩,u),t⟩ a = finiteCaller ⟨k,(⟨M,l⟩,u),t⟩ a := by
  have h : embeddedCut (markedLoop ⟨k,(⟨M,m⟩,u),t⟩) = embeddedCut (markedLoop ⟨k,(⟨M,l⟩,u),t⟩) := rfl
  unfold finiteCaller
  rw [h]
  refine congrArg _ (funext fun pair => ?_)
  cases a with
  | nil => rfl
  | cons i a => cases i <;> exact descendCaller_marks m l u _ _

theorem callerPath_marks (c : FanCaller (ST1.representative M)) (P : ℝ) :
    callerPath (k := k) (⟨M,m⟩,u) c P = callerPath (k := k) (⟨M,l⟩,u) c P := by
  have h : c.target (k := k) (⟨M,m⟩,u) = c.target (k := k) (⟨M,l⟩,u) := rfl
  unfold callerPath
  rw [h, callerTrace_marks m l u c]

theorem callerNode_marks (c : FanCaller (ST1.representative M)) (b : ℕ) (P unit : ℝ) :
    callerNode (k := k) (⟨M,m⟩,u) c b P unit = callerNode (k := k) (⟨M,l⟩,u) c b P unit := by
  have h : c.targetAt (k := k) (⟨M,m⟩,u) = c.targetAt (k := k) (⟨M,l⟩,u) := rfl
  have hd : callerDirection (k := k) (⟨M,m⟩,u) c = callerDirection (k := k) (⟨M,l⟩,u) c := rfl
  unfold callerNode
  rw [h, hd, callerTrace_marks m l u c, callerPath_marks m l u c]

theorem finitePrimary_marks (t : ST1.Flag (ST4.size k)) (P unit : ℝ) (a : List ℕ) :
    finitePrimary ⟨k,(⟨M,m⟩,u),t⟩ P unit a = finitePrimary ⟨k,(⟨M,l⟩,u),t⟩ P unit a := by
  simp only [finitePrimary]
  rw [finiteCaller_marks m l u t a]
  cases finiteCaller ⟨k,(⟨M,l⟩,u),t⟩ a with
  | none => rfl
  | some c => exact congrArg Sum.inr (callerNode_marks m l u c _ P unit)

end CriticalFK.P505
