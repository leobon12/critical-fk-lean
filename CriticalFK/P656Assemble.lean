import CriticalFK.P656Halt

/-! P656: assemble the finite trace, retaining the actual inclusions of all darts. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P656
open I01 S03 S08 S48 F14

variable {k : ℕ} {x : FiniteSample k}

def Matches {D : Filling} (f : DiskDart D.2 → TutteSide (ST1.representative x.1.1))
    (tr : List (PeelEvent (ST1.representative x.1.1))) (l : List (Piece D)) : Prop :=
  ∀ (i : ℕ) (a : PeelEvent (ST1.representative x.1.1)), tr[i]?=some a → ∃ P : Piece D, l[i]?=some P ∧ P.filling=a.child.filling ∧
    ∃ σ : DiskDart P.filling.2 ≃ DiskDart a.child.filling.2,
      ∀ b, a.child.dart (σ b)=f (P.dart b)

theorem assemble (fuel : ℕ) :
    ∀ (z : PeelState (ST1.representative x.1.1)), z.Valid → Placed z.disk →
    Fintype.card (DiskDart z.disk.filling.2) < fuel →
    ∀ (D : Filling) (T : Piece D) (r : DiskDart T.filling.2 ≃ DiskDart z.disk.filling.2),
    Rooted z T.filling r →
    ∀ f : DiskDart D.2 → TutteSide (ST1.representative x.1.1),
    (∀ b, f (T.dart b)=z.disk.dart (r b)) →
    ∃ κ l, Run D T z.frame.lengths ((peelTrace x fuel z).map (·.step)) l ∧
      P480.Full κ T.filling z.frame.lengths ((peelTrace x fuel z).map (·.step))
        (l.map Piece.filling) ∧ Matches f (peelTrace x fuel z) l := by
  induction fuel with
  | zero => intro z hz h hf; omega
  | succ fuel ih =>
    intro z hz h hf D T r hr f he
    have hp : T.filling.1=z.frame.lengths.perimeter := hr.per.trans (valid_perimeter hz)
    cases hn : nextPeel x z with
    | none =>
      obtain ⟨s,hs⟩ := halt_of_none hz h hr hn
      refine ⟨fun _ => s,[T],?_,?_,?_⟩
      · simpa only [peelTrace,hn,List.map_nil] using Run.stop T z.frame.lengths hp
      · simpa only [peelTrace,hn,List.map_nil,List.map_cons] using
          (show P480.Full (fun _ => s) T.filling z.frame.lengths [] [T.filling] from ⟨hp,rfl,hs⟩)
      · intro i a ha
        simp [peelTrace,hn] at ha
    | some a =>
      have ha := nextPeel_some hn
      obtain ⟨L⟩ := event_lift hr ha
      let C : Piece T.filling := ⟨a.child.filling,L.childMap⟩
      let R : Piece T.filling := ⟨L.filling,L.restMap⟩
      have hA : P480.FAttach T.filling a.step C.filling R.filling := ⟨C,R,rfl,rfl,L.attach⟩
      have hsmall : Fintype.card (DiskDart a.after.disk.filling.2) < fuel := by
        have hh := event_smaller ha
        omega
      have hrest : ∀ b, f ((T.under R).dart b)=a.after.disk.dart (L.rootMap b) := by
        intro b
        exact (he (L.restMap b)).trans (L.rest_eq b)
      obtain ⟨κ,l,hrun,hfull,hmatch⟩ := ih a.after ha.2.1 (event_placed h ha).2 hsmall
        D (T.under R) L.rootMap L.rooted f hrest
      let s : Side := match a.step with | .bridge _ _ => .left | .face t _ => t
      let κ' : ℕ → Side := fun n => match n with | 0 => s | i+1 => κ i
      have hfit : P480.Fits (κ' 0) a.step := by
        dsimp only [κ',s]
        cases a.step <;> simp [P480.Fits]
      refine ⟨κ',T.under C::l,?_,?_,?_⟩
      · simpa only [peelTrace,hn,List.map_cons] using
          Run.step T z.frame.lengths a.after.frame.lengths a.step
            ((peelTrace x fuel a.after).map (·.step)) l C R hp ha.2.2.2.1 hA.child L.attach hrun
      · simp only [peelTrace,hn,List.map_cons]
        exact ⟨C.filling,l.map Piece.filling,R.filling,a.after.frame.lengths,rfl,hp,
          ha.2.2.2.1,hfit,hA,hfull⟩
      · intro i ev hev
        cases i with
        | zero =>
          simp only [peelTrace,hn,List.getElem?_cons_zero,Option.some.injEq] at hev
          subst ev
          refine ⟨T.under C,rfl,rfl,Equiv.refl _,?_⟩
          intro b
          exact ((he (L.childMap b)).trans (L.child_eq b)).symm
        | succ i =>
          simp only [peelTrace,hn,List.getElem?_cons_succ] at hev
          exact hmatch i ev hev

end CriticalFK.P656
