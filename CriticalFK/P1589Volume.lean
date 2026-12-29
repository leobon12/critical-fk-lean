import CriticalFK.P1589Defs
import CriticalFK.P483Volumes

/-! P1589: the volumes of the detached disks of a route add up to at most the volume of the disk. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1589
open I01 S03 S08 S48 P656 P659

variable {k : ℕ} {x : FiniteSample k}

theorem event_volume {z : PeelState (ST1.representative x.1.1)} {a : PeelEvent (ST1.representative x.1.1)}
    (ha : IsPeelEvent x z a) :
    diskVolume a.child.filling.2 + diskVolume a.after.disk.filling.2 ≤ diskVolume z.disk.filling.2 := by
  obtain ⟨⟨f, hf, hf'⟩, ⟨g, hg, hg'⟩⟩ := event_sub ha
  exact P483.volume_add_le f g hf.inj hg.inj
    (fun b c h => P955.event_disjoint ha b c ((hf' b).trans ((congrArg z.disk.dart h).trans (hg' c).symm)))
    (fun a h => (hf.cross a).1 h) (fun a h => (hg.cross a).1 h)

theorem trace_volume (fuel : ℕ) (z : PeelState (ST1.representative x.1.1)) :
    ((peelTrace x fuel z).map fun a => diskVolume a.child.filling.2).sum ≤ diskVolume z.disk.filling.2 := by
  induction fuel generalizing z with
  | zero => simp [peelTrace]
  | succ fuel ih =>
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn]
    | some a =>
      simp only [peelTrace, hn, List.map_cons, List.sum_cons]
      exact (Nat.add_le_add_left (ih a.after) _).trans (event_volume (nextPeel_some hn))

theorem caller_volume (c : FanCaller (ST1.representative x.1.1)) :
    ((callerTrace x c).map fun a => diskVolume a.child.filling.2).sum ≤ diskVolume c.disk.filling.2 := by
  unfold callerTrace
  cases c.target x with
  | none => simp
  | some t => exact trace_volume _ _

end CriticalFK.P1589
