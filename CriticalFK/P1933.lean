import CriticalFK.P1933Tree
import CriticalFK.P1933Own
import CriticalFK.P1885Plan

/-! P1933: **`P1885.Gap2`**: the slots of one source come together and go down one line (`P1885.Joint`), at every realization. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1933
open I01 P866 P1801 P1884 P1885

variable {c : FiniteChartCode}

/-- `Joint` for one code. `Cover` is not used. -/
theorem joint_of (hN : P1629.Normal c) (hS : Steady c) (hO : ∀ x P m, c.Realized x P m → OnceAll c x P m) (hK : Keep c) : Joint c := by
  have hch := P1629.Normal.chains hN
  refine ⟨fun x P m hx s hs ho v hv w hw i r i' r' n h h' hle hbv hbw => ?_, fun x P m hx s hs ho v hv w hw a u b hb hu hLv hLw => ?_,
    fun x P m hx a b w ha hb hLa hLb => ?_, fun x P m hx s hs ho v w hvw a b ha hb hLv hLw => ?_, fun x P m hx s hs ho e he hE => ?_⟩
  all_goals let A : Smp c := ⟨x, P, m, hx, hO _ _ _ hx⟩
  · exact same_of hS A hs ho hv hw h h' hle hbv hbw
  · exact down_of hS A hs ho hv hw hb hu hLv hLw
  · exact line_of hS A ha hb hLa hLb
  · exact tree_of hch hS hK A hs ho hvw ha hb hLv hLw
  · exact own_of hS hN A hs ho he hE

/-- **The slots of one source come together and go down one line.** -/
theorem Gap2_of : CriticalFK.P1885.Gap2 := fun _ _ _ _ _ => .of_forall fun _ => .of_forall fun _ _ _ hN hS hO _ hK => joint_of hN hS hO hK

end CriticalFK.P1933
#print axioms CriticalFK.P1933.Gap2_of
