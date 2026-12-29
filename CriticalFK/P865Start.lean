import CriticalFK.P866Installed

/-! Hence `P550.Gap3` needs no clean
protected sets. -/
namespace CriticalFK.P865
open I01

theorem installed : P866.Installed := by
  intro x p
  unfold P1300.inputs P1300.FreshStart MosaicPiece.inputs
  cases h : p.request <;> simp only [MosaicRequest.address] <;> congr! 2
  rename_i a _ _
  by_cases hh : p.last = 0 ∧ ((mosaicCaller x a).map (·.fresh)).getD false = true
  · exact (ite_eq_left hh).trans (ite_eq_left hh).symm
  · exact (ite_eq_right hh).trans (ite_eq_right hh).symm

theorem startSafe : CriticalFK.P866.Gap1 := P866.Gap1_of_installed installed

#print axioms startSafe
end CriticalFK.P865
