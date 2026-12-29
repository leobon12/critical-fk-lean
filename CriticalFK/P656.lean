import CriticalFK.P656Assemble
import CriticalFK.P656Tape
import CriticalFK.P656Initial
import CriticalFK.P656FanPlaced

/-! P656: every finite caller is the rooted finite-disk exploration, with its actual dart inclusions. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P656
open I01 S03 S08 S48

/-- The conclusion holds for every seed, hence also almost everywhere under the seed law. -/
theorem CallerExplores_of : CriticalFK.S48.CallerExplores := by
  intro D J hJ
  apply Filter.Eventually.of_forall
  intro u w a c hc ht
  have hvalid := fan_valid D J u w a hc
  have hplaced := fan_placed D J hJ u w a hc
  obtain ⟨E,r,hE,hroot⟩ := fan_reroot D J u w a hc ht
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp ht
  let z : PeelState (ST1.representative (seeded J u).1.1) :=
    ⟨c.disk,frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩
  have hz : z.Valid := caller_initial hvalid ht
  have hr : Rooted z E r := caller_initial_root hvalid ht hroot
  have hf : Fintype.card (DiskDart z.disk.filling.2) < 6*(J.index+1)+1 := by
    have hh := Fintype.card_le_of_injective c.disk.dart hvalid.1
    rw [P70.tutteSide_card] at hh
    exact Nat.lt_succ_of_le hh
  obtain ⟨κ,l,hrun,hfull,hmatch⟩ := assemble (x := seeded J u) (6*(J.index+1)+1)
    z hz hplaced hf E (wholePiece E) r hr (fun b => c.disk.dart (r b)) (fun _ => rfl)
  obtain ⟨τ,hτ,hκ⟩ := tape_realization z.frame.lengths κ
  have hper : E.1=z.frame.lengths.perimeter := hr.per.trans (valid_perimeter hz)
  have htrace : callerTrace (seeded J u) c=peelTrace (seeded J u) (6*(J.index+1)+1) z := by
    simp only [callerTrace,ht,routeTrace,z]
  have hsplit : callerSplit (seeded J u) c=z.frame.lengths := by
    simp only [callerSplit,ht,Option.getD_some,z]
  refine ⟨τ,E,r,l,hroot,?_,?_⟩
  · rw [hsplit,callerSteps,htrace]
    refine ⟨hE,?_,hrun,?_,?_⟩
    · rw [hper]
      exact hτ.symm
    · apply (P480.fairWord_iff _ _).mpr
      rw [hκ]
      exact hfull.run.2
    · intro w' l' hrun' hfair
      have hfair' := (P480.fairWord_iff _ _).mp hfair
      rw [hκ] at hfair'
      exact (hfull.max (P480.frun_of_run hrun') hfair').1
  · rw [htrace]
    exact hmatch

end CriticalFK.P656

#print axioms CriticalFK.P656.CallerExplores_of
