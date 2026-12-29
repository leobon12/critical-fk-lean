import CriticalFK.P1941Draw
import CriticalFK.P192Jordan
import CriticalFK.P613LoopGlue

/-! P1941, part 2: the step of a sample is a function of `kn` (disk, target, exploration, disks of the pieces, spare variables) and of the nested loops of the
pieces (`step_same`): the loops of the disk are the boundaries of the positive pieces and the loops of the pieces. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P1941
open S44 (levelLaw)
open P650
open P1720 (q0 e1 e1_inj same_br same_pc same_dsk fld_none ex)
open ST3 (LoopCollection Occurrence occurrenceLoop)

/-- Two collections of disjoint simple loops with the same traces. -/
theorem coll_le {Γ Γ' : LoopCollection} (h : Γ.IsSimpleDisjoint) (h' : Γ'.IsSimpleDisjoint)
    (e : ∀ i : Occurrence Γ, ∃ j : Occurrence Γ', (occurrenceLoop i).trace = (occurrenceLoop j).trace) (a : ST3.NonconstantLoop) :
    Γ.multiplicity a ≤ Γ'.multiplicity a := by
  have h1 : Γ.multiplicity a ≤ 1 := by
    by_contra hlt
    have := P613.occurrence_trace_injective h (a₁ := ⟨(a,0),by show 0 < Γ.multiplicity a; omega⟩) (a₂ := ⟨(a,1),by show 1 < Γ.multiplicity a; omega⟩) rfl
    exact absurd (congrArg (fun i : Occurrence Γ => i.1.2) this) (by simp)
  rcases Nat.eq_zero_or_pos (Γ.multiplicity a) with h0 | h0
  · omega
  · obtain ⟨j, hj⟩ := e ⟨(a,0),h0⟩
    have h2 : a.1 = occurrenceLoop j := P192.simple_eq_of_trace (h.1 ⟨(a,0),h0⟩) (h'.1 j) hj
    have h3 : a = j.1.1 := Subtype.ext h2
    have := j.2
    rw [← h3] at this
    omega

theorem coll_ext {Γ Γ' : LoopCollection} (h : Γ.IsSimpleDisjoint) (h' : Γ'.IsSimpleDisjoint)
    (e : ∀ i : Occurrence Γ, ∃ j : Occurrence Γ', (occurrenceLoop i).trace = (occurrenceLoop j).trace)
    (e' : ∀ i : Occurrence Γ', ∃ j : Occurrence Γ, (occurrenceLoop i).trace = (occurrenceLoop j).trace) : Γ = Γ' := by
  have : ∀ a, Γ.multiplicity a = Γ'.multiplicity a := fun a => le_antisymm (coll_le h h' e a) (coll_le h' h e' a)
  obtain ⟨m, f⟩ := Γ
  obtain ⟨m', f'⟩ := Γ'
  obtain rfl : m = m' := funext this
  rfl

variable {w w' : Smp}

theorem same_cht (h : smp w = smp w') (he : ex w.2 = ex w'.2) (n : ℕ) : cht w n = cht w' n := by
  unfold cht; rw [same_pc h, same_dsk h he]

theorem loops_le (hL : Loops w) (hL' : Loops w') (h : smp w = smp w') (he : ex w.2 = ex w'.2) (hn : ∀ n, nst (fld w n) = nst (fld w' n))
    (i : Occurrence (nst w.1.2.2)) : ∃ j : Occurrence (nst w'.1.2.2), (occurrenceLoop i).trace = (occurrenceLoop j).trace := by
  rcases hL.all i with ⟨n, c, hc, hp, e⟩ | ⟨n, c, hc, j, e⟩
  · obtain ⟨j, hj, -⟩ := hL'.pos n c ((same_pc h n).symm.trans hc) hp
    exact ⟨j, e.trans hj.symm⟩
  · have key : ∀ (Γ : LoopCollection) (hΓ : nst (fld w n) = Γ) (j : Occurrence (nst (fld w n))),
        ∃ j' : Occurrence Γ, (occurrenceLoop j').trace = (occurrenceLoop j).trace := by
      rintro _ rfl j; exact ⟨j, rfl⟩
    obtain ⟨j', hj'⟩ := key _ (hn n) j
    obtain ⟨k, hk, -⟩ := hL'.kid n c ((same_pc h n).symm.trans hc) j'
    exact ⟨k, by rw [e, hk, hj', same_cht h he]⟩

/-- The loops of the pieces, in the order of the sizes. -/
def kidLoops (w : Smp) (i : ℕ) : LoopCollection := nst (kidFld w i)

/-- **The step is a function of what is known and of the loops of the pieces.** -/
theorem step_same (g : Good w) (g' : Good w') (h : kn w = kn w') (hl : kidLoops w = kidLoops w') : step w = step w' := by
  obtain ⟨h1, h2⟩ := e1_inj g.nc g'.nc (congrArg (fun z : Kn => z.1.2) h)
  have hp := same_path h1
  have hn : ∀ n, nst (fld w n) = nst (fld w' n) := fun n => by
    by_cases hs : (S07.jumpEnumeration (path w) n).isSome
    · obtain ⟨i, rfl⟩ := g.ranks.2.2 n hs
      have := congrFun hl i
      unfold kidLoops kidFld at this
      rwa [← hp] at this
    · have h0 : pc w n = none := by unfold pc; rw [Option.not_isSome_iff_eq_none.1 hs]
      rw [fld_none h0, fld_none ((same_pc h1 n).symm.trans h0)]
      exact congrArg nst (congrFun (congrArg (fun z : Kn => z.2) h) n)
  have hd : nst w.1.2.2 = nst w'.1.2.2 := coll_ext g.geo.1.2.2.2.2.1 g'.geo.1.2.2.2.2.1 (loops_le g.loops g'.loops h1 h2 hn)
    (loops_le g'.loops g.loops h1.symm h2.symm fun n => (hn n).symm)
  have hq : w.1.1 = w'.1.1 := congrArg (fun z : Kn => z.1.1.1) h
  unfold step
  rw [hd, hq, same_br h1]
  congr 1
  · funext n; rw [same_cht h1 h2]
  · funext n; rw [same_dsk h1 h2, hn]

end CriticalFK.P1941
#print axioms CriticalFK.P1941.step_same
