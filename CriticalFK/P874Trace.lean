import CriticalFK.I01DefsMosaicRequests
import CriticalFK.P505Incidence

/-! P874: the states read by a request are the states of the actual peeling. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P874
open I01

section one
variable {k : ℕ} {x : FiniteSample k}

/-- State number `i` of a trace started at `z`. -/
def stateAt (z : PeelState (ST1.representative x.1.1))
    (l : List (PeelEvent (ST1.representative x.1.1))) (i : ℕ) :
    Option (PeelState (ST1.representative x.1.1)) :=
  if i = 0 then some z else (l[i-1]?).map (·.after)

theorem peelTrace_state (fuel : ℕ) (z : PeelState (ST1.representative x.1.1)) (i : ℕ) {a}
    (h : (peelTrace x fuel z)[i]? = some a) :
    ∃ y, stateAt z (peelTrace x fuel z) i = some y ∧ IsPeelEvent x y a := by
  induction fuel generalizing z i with
  | zero => simp [peelTrace] at h
  | succ fuel ih =>
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn] at h
    | some b =>
      simp only [peelTrace, hn] at h ⊢
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        exact ⟨z, rfl, P505.nextPeel_certificate hn⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at h
        obtain ⟨y, hy, hp⟩ := ih b.after i h
        refine ⟨y, ?_, hp⟩
        cases i with
        | zero => simpa [stateAt] using hy
        | succ i => simpa [stateAt] using hy
end one

variable {x : PalmSample} {a : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)}

/-- The state before the first step. -/
def start (x : PalmSample) (c : FanCaller (ST1.representative x.2.1.1.1)) :
    PeelState (ST1.representative x.2.1.1.1) :=
  ⟨c.disk, frameAt c.disk.boundary c.sourceIndex
    (c.disk.boundary.idxOf ((c.target x.2.1).getD c.active))⟩

theorem requestTrace_eq (hc : mosaicCaller x a = some c) :
    mosaicTrace x a = callerTrace x.2.1 c := by simp [mosaicTrace, hc]

theorem requestState_eq (hc : mosaicCaller x a = some c) (i : ℕ) :
    mosaicState x a i = stateAt (start x c) (mosaicTrace x a) i := by
  rw [requestTrace_eq hc]
  simp only [mosaicState, hc, stateAt, start, bind, Option.bind]

theorem requestState_zero (hc : mosaicCaller x a = some c) :
    mosaicState x a 0 = some (start x c) := by rw [requestState_eq hc]; rfl

theorem requestState_succ (hc : mosaicCaller x a = some c) {i : ℕ} {e}
    (h : (mosaicTrace x a)[i]? = some e) : mosaicState x a (i+1) = some e.after := by
  rw [requestState_eq hc]; simp [stateAt, h]

theorem request_event (hc : mosaicCaller x a = some c) {i : ℕ} {e}
    (h : (mosaicTrace x a)[i]? = some e) :
    ∃ y, mosaicState x a i = some y ∧ IsPeelEvent x.2.1 y e := by
  rw [requestState_eq hc]
  rw [requestTrace_eq hc] at h ⊢
  unfold callerTrace at h ⊢
  cases ht : c.target x.2.1 with
  | none => simp [ht] at h
  | some t =>
    simp only [ht] at h ⊢
    have hs : start x c = ⟨c.disk, frameAt c.disk.boundary c.sourceIndex
        (c.disk.boundary.idxOf t)⟩ := by simp [start, ht]
    rw [hs]
    exact peelTrace_state _ _ i h

end CriticalFK.P874
