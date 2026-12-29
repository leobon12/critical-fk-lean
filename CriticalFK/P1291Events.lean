import CriticalFK.P1291Fork
import CriticalFK.P659Traces

/-! P1291: the traces towards two targets of related maps agree until the second target leaves
the side `s` of the first route. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1291
open I01 S03 S08 P656 P659

variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l}

theorem get_other (b : SideLengths) (s : Side) (v : ℕ) :
    (b.set s v).get s = v ∧ (b.set s v).get s.other = b.get s.other ∧
    (b.set s.other v).get s = b.get s ∧ (b.set s.other v).get s.other = v := by
  cases s <;> simp [SideLengths.set, SideLengths.get, F14.Side.other]

theorem lengths_side (f : SlotFrame) (s : Side) : f.lengths.get s = (f.sideList s).length := by
  cases s <;> rfl

theorem lengths_ext (b c : SideLengths) (s : Side) (h : b.get s = c.get s)
    (h' : b.get s.other = c.get s.other) : b = c := by
  cases b; cases c; cases s <;> simp_all [SideLengths.get, F14.Side.other]

theorem Fork.lengthStep {s h f g f' g' a} (H : Fork s h f g) (H' : Fork s h f' g')
    (hs : S08.lengthStep f.lengths a = some f'.lengths) :
    S08.lengthStep g.lengths a = some g'.lengths := by
  have a1 := H.near_length; have a2 := H.far_length
  have b1 := H'.near_length; have b2 := H'.far_length
  have c := H'.lt
  simp only [← lengths_side] at a1 a2 b1 b2 c
  cases a with
  | bridge t j =>
    simp only [S08.lengthStep] at hs ⊢
    split_ifs at hs with h1
    have hs := Option.some.inj hs
    rcases side_cases s t with rfl | rfl
    · have e1 := congrArg (·.get t) hs; have e2 := congrArg (·.get t.other) hs
      simp only [(get_other _ _ _).1, (get_other _ _ _).2.1] at e1 e2
      rw [ite_eq_left (by omega)]
      refine congrArg some (lengths_ext _ _ t ?_ ?_)
      · rw [(get_other _ _ _).1]; omega
      · rw [(get_other _ _ _).2.1]; omega
    · have e1 := congrArg (·.get s) hs; have e2 := congrArg (·.get s.other) hs
      simp only [(get_other _ _ _).2.2.1, (get_other _ _ _).2.2.2] at e1 e2
      rw [ite_eq_left (by omega)]
      refine congrArg some (lengths_ext _ _ s ?_ ?_)
      · rw [(get_other _ _ _).2.2.1]; omega
      · rw [(get_other _ _ _).2.2.2]; omega
  | face t runs =>
    simp only [S08.lengthStep] at hs ⊢
    split_ifs at hs with h1
    have hs := Option.some.inj hs
    rcases side_cases s t with rfl | rfl
    · have e1 := congrArg (·.get t) hs; have e2 := congrArg (·.get t.other) hs
      simp only [(get_other _ _ _).1, (get_other _ _ _).2.1] at e1 e2
      rw [ite_eq_left ⟨h1.1, by omega⟩]
      refine congrArg some (lengths_ext _ _ t ?_ ?_)
      · rw [(get_other _ _ _).1]; omega
      · rw [(get_other _ _ _).2.1]; omega
    · have e1 := congrArg (·.get s) hs; have e2 := congrArg (·.get s.other) hs
      simp only [(get_other _ _ _).2.2.1, (get_other _ _ _).2.2.2] at e1 e2
      rw [ite_eq_left ⟨h1.1, by omega⟩]
      refine congrArg some (lengths_ext _ _ s ?_ ?_)
      · rw [(get_other _ _ _).2.2.1]; omega
      · rw [(get_other _ _ _).2.2.2]; omega

theorem Fork.valid {s h g} {z : PeelState (ST1.representative x.1.1)}
    (H : Fork s h z.frame g) (hz : z.Valid) : (PeelState.mk z.disk g).Valid := by
  refine ⟨hz.1, H.rotated.nodup_iff.2 hz.2.1, ?_⟩
  obtain ⟨i, hi⟩ := hz.2.2
  have h1 : z.disk.boundary.IsRotated g.slots.reverse :=
    (show z.disk.boundary.IsRotated z.frame.slots.reverse from ⟨i, hi.symm⟩).trans
      H.rotated.symm.reverse
  obtain ⟨j, hj⟩ := h1
  exact ⟨j, hj.symm⟩

/-- One event, seen from the second target in the same map. -/
theorem fork_event {s h g} {z : PeelState (ST1.representative x.1.1)}
    {a : PeelEvent (ST1.representative x.1.1)} (H : Fork s h z.frame g)
    (ha : IsPeelEvent x z a) (hh : h < (a.after.frame.sideList s).length) :
    ∃ g', IsPeelEvent x ⟨z.disk, g⟩ ⟨a.step, a.instruction, a.child, ⟨a.after.disk, g'⟩⟩ ∧
      Fork s h a.after.frame g' := by
  have hz := ha.1
  have hgv := H.valid hz
  have hb : g.target ∈ z.disk.boundary := by
    obtain ⟨i, hi⟩ := hgv.2.2
    rw [← List.mem_rotate (n := i), ← hi, List.mem_reverse]
    simp [SlotFrame.slots]
  obtain ⟨D, t, act, le, ri⟩ := z
  obtain ⟨t', act', le', ri'⟩ := g
  obtain ⟨step, inst, C, ⟨E, f'⟩⟩ := a
  have hact : act' = act := H.active
  subst hact
  obtain ⟨g', hg', H'⟩ := fork_slot H hz.2.1 ha.2.2.1 hh (by
    intro s' m xs e hi hm
    dsimp only at hi
    subst hi
    cases step with
    | bridge => exact ha.2.2.2.2.elim
    | face => exact (ha.2.2.2.2.2.2.2.1 _ hm).2 hb)
  exact ⟨g', ⟨hgv, H'.valid (z := ⟨E, f'⟩) ha.2.1, hg', H.lengthStep H' ha.2.2.2.1,
    ha.2.2.2.2⟩, H'⟩

/-- Same step, and the two side lengths differ by the height of the second target. -/
def Shifted (s : Side) (h : ℕ) (a : PeelEvent (ST1.representative x.1.1))
    (a' : PeelEvent (ST1.representative y.1.1)) : Prop :=
  a.step = a'.step ∧ a'.after.frame.lengths.get s + (h + 1) = a.after.frame.lengths.get s ∧
    a'.after.frame.lengths.get s.other = a.after.frame.lengths.get s.other + (h + 1)

/-- **The two routes agree** as long as the side `s` stays longer than the height. -/
theorem trace_fork (S : Across x y) {s : Side} {h : ℕ} (fuel : ℕ) :
    ∀ (fuel' : ℕ) (z : PeelState (ST1.representative x.1.1)) (g : SlotFrame)
      (z' : PeelState (ST1.representative y.1.1)), z.Valid → z'.Valid →
      Located z.disk → Located z'.disk → Fork s h z.frame g → StateRel S ⟨z.disk, g⟩ z' →
      Fintype.card (DiskDart z'.disk.filling.2) < fuel' → ∀ n : ℕ,
      (∀ i < n, ∀ a : PeelEvent (ST1.representative x.1.1), (peelTrace x fuel z)[i]? = some a → h < (a.after.frame.sideList s).length) →
      ∀ i < n, ∀ a : PeelEvent (ST1.representative x.1.1), (peelTrace x fuel z)[i]? = some a →
        ∃ a', (peelTrace y fuel' z')[i]? = some a' ∧ Shifted s h a a' := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ n _ i _ a ha; simp [peelTrace] at ha
  | succ fuel ih =>
    intro fuel' z g z' hv hv' hz hz' H hS hf n hn i hi a ha
    cases fuel' with
    | zero => omega
    | succ fuel' =>
      cases hp : nextPeel x z with
      | none => simp [peelTrace, hp] at ha
      | some b =>
        have hb := nextPeel_some hp
        have h0 := hn 0 (by omega) b (by simp [peelTrace, hp])
        obtain ⟨g', hb', H'⟩ := fork_event H hb h0
        obtain ⟨c, hc⟩ := event_exists_transfer S (z := ⟨z.disk, g⟩) hz hz'.toPlaced hv' hS hb'
        cases hq : nextPeel y z' with
        | none => exact (nextPeel_none hq ⟨c, hc⟩).elim
        | some b' =>
          have hc := nextPeel_some hq
          obtain ⟨e1, e2, e3⟩ := events_related S (z := ⟨z.disk, g⟩) hz hz' hS hb' hc
          have hl : b'.after.frame.lengths = g'.lengths := by
            rw [e3.2]; exact frameMap_lengths _ _
          simp only [peelTrace, hp, hq] at ha hn ⊢
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
            subst ha
            refine ⟨b', by simp, e1, ?_, ?_⟩
            · rw [hl, lengths_side, lengths_side]; exact H'.near_length
            · rw [hl, lengths_side, lengths_side]; exact H'.far_length
          | succ i =>
            simp only [List.getElem?_cons_succ] at ha ⊢
            exact ih fuel' b.after g' b'.after hb.2.1 hc.2.1 (event_located hz hb).2
              (event_located hz' hc).2 H' e3 (by have := event_smaller hc; omega) (n - 1)
              (fun i hi a ha => hn (i + 1) (by omega) a (by simpa using ha)) i (by omega) a ha

end CriticalFK.P1291
