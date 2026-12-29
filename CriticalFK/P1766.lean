import CriticalFK.P1766Root
import CriticalFK.P1766Fan
import CriticalFK.P1734Plan

/-! P1766: `P1734.Gap2`. Both fans outside of the survivor of a stopped route correspond. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1766
open S03 S48 I01 P490 P656 P594 P1158 P659 P1734

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop} {l : S12.Address}

/-- The two root callers. -/
theorem roots (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) {d : FC x} (hd : finiteCaller x l = some d) (hD : core d.disk = core D)
    (a : S12.Address) (ha : a = [] ∨ a = [0]) : Option.Rel (CallerLift D D' ρ) (finiteCaller x a) (finiteCaller x' a) := by
  obtain ⟨e, he, hc⟩ := chosen_cut P660.ring_law x h.bit
  obtain ⟨e', he', hc'⟩ := chosen_cut P660.ring_law x' h.bit'
  have hsub : ∃ s, rg D ⊆ rg (ringDisk e x.2.2 s) := by
    have hrg : rg d.disk = rg D := congrArg (fun q : Core x => Set.range q.1.2) hD
    rw [← hrg]
    rcases l with _ | ⟨_ | i, m⟩
    · exact ⟨false, P913.descend_subset (x := x.2.1) [] ((finiteCaller_cut hc false []).symm.trans hd)⟩
    · exact ⟨true, P913.descend_subset (x := x.2.1) m ((finiteCaller_cut hc true m).symm.trans hd)⟩
    · exact ⟨false, P913.descend_subset (x := x.2.1) (i :: m) ((finiteCaller_cut hc false (i :: m)).symm.trans hd)⟩
  obtain ⟨s, hs⟩ := hsub
  have key : ∀ t, Option.Rel (CallerLift D D' ρ) (finiteCaller x (sideAddress t [])) (finiteCaller x' (sideAddress t [])) := by
    intro t
    have hr := root_lift h he he' hs t
    rw [finiteCaller_cut hc, finiteCaller_cut hc']
    refine .some (fresh_lift ht hr true fun _ => ?_)
    have H := cut_at he
    have H' := cut_at he'
    rcases Nat.eq_zero_or_pos (ringDisk e x.2.2 t).filling.1 with h0 | h0
    · have out : ∀ {y : PalmSample} (E : ED y), E.filling.1 = 0 → E.outerFlag = E.anchor := by
        intro y E h0
        have : boundaryDart E.filling.2 0 = none := by
          cases hd : boundaryDart E.filling.2 0 with
          | none => rfl
          | some a => exact absurd (pos_of_dart a) (by omega)
        simp [EmbeddedDisk.outerFlag, this]
      rw [out _ h0, out _ (hr.per.trans h0)]
      unfold physicalDirection loopSign
      exact congrArg (fun v => decide (v < _)) (ht.loops _ _ h.start).symm
    · exact outer_direction h ht hr ((ringSides_of_cut e H.pos h.bit H.flip H.next H.cross H.start).located t)
        ((ringSides_of_cut e' H'.pos h.bit' H'.flip H'.next H'.cross H'.start).located t) h0
  rcases ha with rfl | rfl
  · exact key false
  · exact key true

/-- **Piece 2 of the plan P1734.** -/
theorem Gap2_of : CriticalFK.P1734.Gap2 := fun hT hS _ _ _ _ _ _ _ h ht hd hD l1 l2 hc hp =>
  fan_of hT hS h ht (roots h ht hd hD) hd hD l1 l2 hc hp

#print axioms Gap2_of
end CriticalFK.P1766
