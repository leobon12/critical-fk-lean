import CriticalFK.I01StatementsTop
import CriticalFK.P418Moving

/-! P501: `I01.FiniteLawIdentification`, pp.3--5,211, from P418 (`finiteJoint_eq`): the two finite
observations agree sample by sample (one uniformization, one loop value for every interface occurrence). -/
noncomputable section
namespace CriticalFK.P501

theorem FiniteLawIdentification_of : CriticalFK.I01.FiniteLawIdentification :=
  fun h n a => (P418.finiteJoint_eq n a).trans (ST4.finiteRandom_exact_of h n a).symm

end CriticalFK.P501
