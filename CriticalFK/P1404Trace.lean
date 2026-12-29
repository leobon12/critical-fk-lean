import CriticalFK.P952Law
import CriticalFK.P959Fresh
import CriticalFK.P656EventPlaced
import CriticalFK.P659CallerTrace
import CriticalFK.P872Geometry

/-! P1404: a step of the exploration is unchanged if only signs of loops away from its ring change; so the exploration is unchanged up to
the last step whose ring keeps its signs. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1404
open I01 S03 S08 S48 P490 P656 P659 F14

variable {k : ℕ} {y : ST1.Sample (ST4.size k)}

/-- The signs of the ring of the event `e` at `z` agree for the two tapes. -/
def SameRing (u v : Seeds) (z : PeelState (ST1.representative y.1)) (e : PeelEvent (ST1.representative y.1)) : Prop :=
  ∀ t, (.inl t : TutteSide (ST1.representative y.1)) ∈ range z.disk.dart → .inl t ∉ range e.child.dart → .inl t ∉ range e.after.disk.dart →
    u (0,[],physicalLoopKey (ST1.representative y.1) t) = v (0,[],physicalLoopKey (ST1.representative y.1) t)

theorem ring_sign {u v : Seeds} {z : PeelState (ST1.representative y.1)} (hz : Located z.disk)
    {e : PeelEvent (ST1.representative y.1)} (he : IsPeelEvent (k:=k) (y,u) z e) (h : SameRing u v z e)
    {d} (hd : sideNumber (z.disk.dart d) = z.frame.active) (s runs) (hs : e.step = .face s runs) :
    loopSign u (P959.ringKey z d) = loopSign v (P959.ringKey z d) := by
  rcases e with ⟨step, inst, C, Z⟩
  obtain ⟨hv, -, -, -, hm⟩ := he
  dsimp only at hm hs
  subst hs
  cases inst with
  | bridge => cases hm
  | face s' degree xs co =>
    obtain ⟨-, -, ⟨hk, hsum, hper, f, hf, hC, hR, -, -, i, t, ht, -⟩, -⟩ := hm
    have hr := P959.ring_key hz hv hd hk hsum hper hf i ((runWord s runs)[i])
    rw [ht] at hr
    change physicalLoopKey _ t = _ at hr
    rw [← hr]
    have h1 := h t ⟨_, ht⟩ (by
      rintro ⟨a, ha⟩
      have := f.injective (hv.1 ((hC a).symm.trans (ha.trans ht.symm)))
      simp at this) (by
      rintro ⟨a, ha⟩
      have := f.injective (hv.1 ((hR a).symm.trans (ha.trans ht.symm)))
      simp at this)
    unfold loopSign
    rw [h1]

theorem step_unique {u : Seeds} {z : PeelState (ST1.representative y.1)} (hz : Located z.disk)
    {a b : PeelEvent (ST1.representative y.1)} (ha : IsPeelEvent (k:=k) (y,u) z a) (hb : IsPeelEvent (k:=k) (y,u) z b) :
    a.step = b.step := by
  obtain ⟨D, r, hr⟩ := P656.valid_rooted (x := (y,u)) ha.1
  obtain ⟨L⟩ := event_lift hr ha
  obtain ⟨L'⟩ := event_lift hr hb
  have hp : D.1 = z.frame.lengths.perimeter := hr.per.trans (valid_perimeter ha.1)
  exact (P480.FAttach.unique hp ⟨_,_,rfl,rfl,L.attach⟩ ⟨_,_,rfl,rfl,L'.attach⟩ (P952.event_fits hz hr ha) (P952.event_fits hz hr hb)
    (by rw [ha.2.2.2.1]; exact Option.some_ne_none _) (by rw [hb.2.2.2.1]; exact Option.some_ne_none _)).1

/-- **One step.** -/
theorem next_same {u v : Seeds} {z : PeelState (ST1.representative y.1)} (hz : Located z.disk)
    {e : PeelEvent (ST1.representative y.1)} (he : nextPeel (k:=k) (y,u) z = some e) (h : SameRing u v z e) :
    nextPeel (k:=k) (y,v) z = some e := by
  have he' := P656.nextPeel_some he
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := P873.boundary_dart (P874.active_boundary he'.1)
  have key : ∀ {w w' : Seeds}, (∀ s runs, e.step = .face s runs → loopSign w (P959.ringKey z i) = loopSign w' (P959.ringKey z i)) →
      IsPeelEvent (k:=k) (y,w) z e → ∀ a, IsPeelEvent (k:=k) (y,w) z a → IsPeelEvent (k:=k) (y,w') z a := by
    intro w w' hw hew a ha
    exact P959.event_same_sign hz ha.1 hi (fun s runs hs => hw s runs ((step_unique hz hew ha).trans hs)) ha
  have h1 := ring_sign hz he' h hi
  have hev := key h1 he' e he'
  rw [← he]
  exact P952.nextPeel_of_iff fun a => ⟨key (fun s r hs => (h1 s r hs).symm) hev a, key h1 he' a⟩

/-- **The exploration up to the step T.** -/
theorem trace_same {u v : Seeds} (T : ℕ) : ∀ (fuel : ℕ) (z : PeelState (ST1.representative y.1)), Located z.disk →
    T ≤ (peelTrace (k:=k) (y,u) fuel z).length →
    (∀ i < T, ∀ w e, P874.stateAt (x := (y,u)) z (peelTrace (k:=k) (y,u) fuel z) i = some w →
      (peelTrace (k:=k) (y,u) fuel z)[i]? = some e → SameRing u v w e) →
    (peelTrace (k:=k) (y,v) fuel z).take T = (peelTrace (k:=k) (y,u) fuel z).take T := by
  induction T with
  | zero => intros; simp
  | succ T ih =>
    intro fuel z hz hT h
    cases fuel with
    | zero => simp [peelTrace] at hT
    | succ fuel =>
      cases hn : nextPeel (k:=k) (y,u) z with
      | none => simp [peelTrace, hn] at hT
      | some e =>
        have h0 : SameRing u v z e := h 0 (Nat.succ_pos _) z e rfl (by simp [peelTrace, hn])
        have hn' := next_same hz hn h0
        have hz' := (event_located hz (P656.nextPeel_some hn)).2
        simp only [peelTrace, hn, hn', List.take_succ_cons]
        refine congrArg (List.cons e) (ih fuel e.after hz' (by simpa [peelTrace, hn] using hT) fun i hi w e' hw he' => ?_)
        refine h (i+1) (by omega) w e' ?_ (by simpa [peelTrace, hn] using he')
        cases i with
        | zero => simpa [P874.stateAt, peelTrace, hn] using hw
        | succ i => simpa [P874.stateAt, peelTrace, hn] using hw

end CriticalFK.P1404
