import CriticalFK.P551Readouts

/-! P962: the fan interpreter never reads the area marks. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P962
open I01

variable {k : ℕ} (y : ST1.Sample (ST4.size k))
  (m : ST1.MarkTriple (ST1.representative y.1).1.val) (u : Seeds)

theorem nextPeel_marks : @nextPeel k (⟨y.1,m⟩,u) = @nextPeel k (y,u) := rfl

theorem peelTrace_marks (n : ℕ) (z : PeelState (ST1.representative y.1)) :
    peelTrace (⟨y.1,m⟩,u) n z = peelTrace (y,u) n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    cases e : nextPeel (y,u) z with
    | none =>
      have e' : nextPeel (⟨y.1,m⟩,u) z = none := e
      simp only [peelTrace, e, e']
    | some a =>
      have e' : nextPeel (⟨y.1,m⟩,u) z = some a := e
      simp only [peelTrace, e, e']
      exact congrArg (a :: ·) (ih a.after)

variable (c : FanCaller (ST1.representative y.1))

theorem target_marks : c.target (⟨y.1,m⟩,u) = c.target (y,u) := rfl

theorem trace_marks : callerTrace (⟨y.1,m⟩,u) c = callerTrace (y,u) c := by
  unfold callerTrace
  rw [target_marks]
  split
  · rfl
  · exact peelTrace_marks y m u _ _

theorem children_marks : callerChildren (⟨y.1,m⟩,u) c = callerChildren (y,u) c := by
  have ht : terminalCaller (⟨y.1,m⟩,u) c = terminalCaller (y,u) c := by
    unfold terminalCaller
    rw [target_marks, trace_marks]
  have hd : detachedCaller (⟨y.1,m⟩,u) c = detachedCaller (y,u) c := rfl
  unfold callerChildren
  rw [trace_marks, ht, hd]

theorem descend_marks (a : List ℕ) :
    descendCaller (⟨y.1,m⟩,u) c a = descendCaller (y,u) c a := by
  induction a generalizing c with
  | nil => rfl
  | cons i a ih =>
    simp only [descendCaller, children_marks]
    congr 1
    funext d
    exact ih d

theorem node_marks (birth : ℕ) (P unit : ℝ) :
    callerNode (⟨y.1,m⟩,u) c birth P unit = callerNode (y,u) c birth P unit := by
  have hp : callerPath (⟨y.1,m⟩,u) c P = callerPath (y,u) c P := by
    unfold callerPath
    rw [target_marks, trace_marks]
  unfold callerNode
  rw [hp, trace_marks]
  rfl

theorem callerTree_marks (P unit : ℝ) :
    callerTree (⟨y.1,m⟩,u) c P unit = callerTree (y,u) c P unit := by
  funext a
  unfold callerTree
  rw [descend_marks]
  split
  · rfl
  · rw [node_marks]

end CriticalFK.P962
