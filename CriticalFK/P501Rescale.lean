import CriticalFK.P414Closed
import CriticalFK.P418Moving

/-! P501: `I01.JointRescalingTransfer`, p.212, from P414 (multiply the heights of the whole joint
state by a convergent factor) and U11.7b (P418). -/
noncomputable section
namespace CriticalFK.P501

theorem JointRescalingTransfer_of : CriticalFK.I01.JointRescalingTransfer :=
  P414.JointRescalingTransfer_text P418.U11_7b_of

end CriticalFK.P501
