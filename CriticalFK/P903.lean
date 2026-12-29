import CriticalFK.P903Outline
import CriticalFK.P903Coordinates
import CriticalFK.P903Determination

/-! The field identity for both closed charts of the cut sphere. -/
set_option autoImplicit false
noncomputable section
namespace CriticalFK.P903

theorem Gap2_of : CriticalFK.P622.Gap2 := by
  apply Gap2_plan
  · intro z hz h k hh hk he
    exact rooted_determination hz hh hk he
  · intro h a x hs N hN V f b hf hb he
    exact state_pullback hs N hN hf hb he

#print axioms Gap2_of
end CriticalFK.P903
