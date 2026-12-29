import CriticalFK.P798Interfaces
import CriticalFK.P656Initial
import CriticalFK.P659Located

/-! P952: the first state of the fixed route, rooted at its source. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P952
open I01 S03 S08 S48 P656

theorem interior_injective {D : Filling} (J : JoinedDisk D.1 D.2) :
    Function.Injective J.interior.dart := by
  intro a b h
  exact Sum.inl.inj (Sum.inl.inj (J.darts.symm.injective h))

theorem frameAt_lengths (l : List ℕ) {k i t : ℕ} (hl : l.length=k) (hi : i<k)
    (ht : 0<t) (htk : t<k) :
    (frameAt l i ((i+t)%k)).lengths=P798.relativeSplit k t := by
  have hs : (i+k-(i+t)%k%k)%k=k-t := by
    rw [Nat.mod_mod]
    rcases Nat.lt_or_ge (i+t) k with h | h
    · rw [Nat.mod_eq_of_lt h,show i+k-(i+t)=k-t by omega,Nat.mod_eq_of_lt (by omega)]
    · have h1 : (i+t)%k=i+t-k := by rw [Nat.mod_eq_sub_mod h]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1,
        show i+k-(i+t-k)=(k-t)+k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  simp only [frameAt,hl,hs,SlotFrame.lengths,P798.relativeSplit,List.length_reverse,
    List.length_drop,List.length_take,List.length_rotate]
  congr 1 <;> omega

/-- The start of the fixed route, as a peeling state. -/
def startState {D : Filling} (J : JoinedDisk D.1 D.2) (i t : ℕ) :
    PeelState (ST1.representative J.sample.1) :=
  ⟨J.interior,frameAt J.interior.boundary i ((i+t)%D.1)⟩

theorem start_valid {D : Filling} (J : JoinedDisk D.1 D.2) {i t : ℕ}
    (hi : i<D.1) (ht : 0<t) (htk : t<D.1) : (startState J i t).Valid := by
  have hb : J.interior.boundary.length=D.1 := boundary_length J.interior
  have h1 : i<J.interior.boundary.length := by omega
  have h2 : (i+t)%D.1<J.interior.boundary.length := by
    rw [hb]; exact Nat.mod_lt _ (by omega)
  have hne : i ≠ (i+t)%D.1 := by
    rcases Nat.lt_or_ge (i+t) D.1 with h | h
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega)]; omega
  exact ⟨interior_injective J,
    frameAt_valid _ (boundary_nodup _ (interior_injective J)) h1 h2 hne,
    _,frameAt_reverse _ h1 h2 hne⟩

theorem start_rooted {D : Filling} (J : JoinedDisk D.1 D.2) {i t : ℕ} (hi : i<D.1)
    {E : Filling} {r : DiskDart E.2 ≃ DiskDart J.interior.filling.2}
    (hr : S48.IsReroot E J.interior.filling i r) : Rooted (startState J i t) E r := by
  have hb : J.interior.boundary.length=D.1 := boundary_length J.interior
  have h1 : i<J.interior.boundary.length := by omega
  refine ⟨⟨i,hr⟩,?_⟩
  change (atRoot J.interior E r).boundary[0]?=some (frameAt J.interior.boundary i _).active
  rw [atRoot_boundary _ hr,List.getElem?_rotate (by omega),Nat.zero_add,
    Nat.mod_eq_of_lt h1,frameAt_active _ h1,List.getElem?_eq_getElem h1]
  rfl

theorem start_fuel {D : Filling} (J : JoinedDisk D.1 D.2) :
    Fintype.card (DiskDart J.interior.filling.2)<6*(J.index+1)+1 := by
  have hc := Fintype.card_le_of_injective J.interior.dart (interior_injective J)
  rw [P70.tutteSide_card (ST1.representative J.sample.1)] at hc
  exact Nat.lt_succ_of_le hc

end CriticalFK.P952
