import CriticalFK.P1595Seeds
import CriticalFK.P1404Trace

/-! P1973: a tape whose coins fit the first L steps of a caller makes the same first L steps. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1973
open I01 S03 S08 S48 P490 P656 P659 F14 P952 P1595

variable {k : ℕ} {y : ST1.Sample (ST4.size k)} {u v : Seeds}

/-- One step. -/
theorem next_fits {z : PeelState (ST1.representative y.1)} (hz : Located z.disk) {E : Filling} {r} (hr : Rooted z E r)
    {e : PeelEvent (ST1.representative y.1)} (he : nextPeel (k:=k) (y,u) z = some e)
    (hf : P480.Fits (dirOf v (loopAt ⟨E, z.disk.dart ∘ r⟩)) e.step) : nextPeel (k:=k) (y,v) z = some e := by
  have hu := P656.nextPeel_some he
  have hv : IsPeelEvent (k:=k) (y,v) z e := P952.event_transfer hz hr hu hf
  rw [← he]
  refine P952.nextPeel_of_iff fun a => ⟨fun ha => ?_, fun ha => ?_⟩
  · refine P952.event_transfer hz hr ha ?_
    rw [P1404.step_unique hz ha hv]; exact P952.event_fits hz hr hu
  · refine P952.event_transfer hz hr ha ?_
    rw [P1404.step_unique hz ha hu]; exact hf

/-- A route. -/
theorem trace_fits (L : ℕ) : ∀ (fuel : ℕ) (z : PeelState (ST1.representative y.1)) (E : Filling)
    (r : DiskDart E.2 ≃ DiskDart z.disk.filling.2), Located z.disk → Rooted z E r →
    L ≤ (peelTrace (k:=k) (y,u) fuel z).length →
    (∀ l Q, Walk ⟨E, z.disk.dart ∘ r⟩ (((peelTrace (k:=k) (y,u) fuel z).take L).map (·.step)) l Q →
      ∀ (i : ℕ) (p : Pict (ST1.representative y.1) × Pict (ST1.representative y.1)) (a : Step), l[i]? = some p →
        (((peelTrace (k:=k) (y,u) fuel z).take L).map (·.step))[i]? = some a → P480.Fits (dirOf v (loopAt p.1)) a) →
    (peelTrace (k:=k) (y,v) fuel z).take L = (peelTrace (k:=k) (y,u) fuel z).take L := by
  induction L with
  | zero => intros; simp
  | succ L ih =>
    intro fuel z E r hz hr hL h
    cases fuel with
    | zero => simp [peelTrace] at hL
    | succ fuel =>
      cases hn : nextPeel (k:=k) (y,u) z with
      | none => simp [peelTrace, hn] at hL
      | some e =>
        have he := P656.nextPeel_some hn
        obtain ⟨F, r', hc, hr'⟩ := event_cut (x := (y,u)) hr he
        have hz' := (event_located hz he).2
        simp only [peelTrace, hn, List.take_succ_cons, List.map_cons, List.length_cons, Nat.add_le_add_iff_right] at hL h
        obtain ⟨l, Q, hw, -⟩ := trace_walk (x := (y,u)) fuel e.after L F r' hz' hr'
        have hn' : nextPeel (k:=k) (y,v) z = some e := next_fits hz hr hn (h _ _ (.cons hc hw) 0 _ _ rfl rfl)
        simp only [peelTrace, hn, hn', List.take_succ_cons]
        refine congrArg (List.cons e) (ih fuel e.after F r' hz' hr' hL fun l' Q' hw' i p a hp ha => ?_)
        exact h _ _ (.cons hc hw') (i+1) p a (by simpa using hp) (by simpa using ha)

/-- The coins of the tape v fit the steps w of the caller c. -/
def Coins (y : ST1.Sample (ST4.size k)) (v : Seeds) (c : FanCaller (ST1.representative y.1)) (w : List Step) : Prop :=
  ∀ (i : ℕ) (p : Pict (ST1.representative y.1) × Pict (ST1.representative y.1)) (a : Step),
    (chain (k:=k) (y,v) c w)[i]? = some p → w[i]? = some a → P480.Fits (dirOf v (loopAt p.1)) a

/-- A caller. -/
theorem caller_fits {c : FanCaller (ST1.representative y.1)} (hc : CallerValid (x := (y,u)) c) (hl : Located c.disk) {L : ℕ}
    (ht : c.target (k:=k) (y,v) = c.target (k:=k) (y,u)) (hL : L ≤ (callerTrace (k:=k) (y,u) c).length)
    (h : Coins y v c (stepsOf (k:=k) (y,u) c L)) :
    (callerTrace (k:=k) (y,v) c).take L = (callerTrace (k:=k) (y,u) c).take L := by
  cases hg : c.target (k:=k) (y,u) with
  | none => simp [callerTrace, ht, hg]
  | some t =>
    obtain ⟨E, r, hr⟩ := P480.rer_exists c.sourceIndex c.disk.filling
    have hs : startOf (pictOf c.disk) c.sourceIndex = ⟨E, c.disk.dart ∘ r⟩ := startOf_eq (P := pictOf c.disk) hr
    simp only [Coins, chain, hs, stepsOf, callerTrace, ht, hg, routeTrace] at hL h ⊢
    refine trace_fits L _ _ E r hl (caller_initial_root (x := (y,u)) hc hg hr) hL fun l Q hw i p a hp ha => ?_
    refine h i p a ?_ ha
    rw [chainOf_eq hw]; exact hp

/-- The coins of a tape fit its own steps. -/
theorem coins_self {c : FanCaller (ST1.representative y.1)} (hc : CallerValid (x := (y,v)) c) (hl : Located c.disk) (L : ℕ) :
    Coins y v c (stepsOf (k:=k) (y,v) c L) := by
  obtain ⟨Q, -, -, -, h, -⟩ := caller_chain (x := (y,v)) hc hl L
  exact h

end CriticalFK.P1973
