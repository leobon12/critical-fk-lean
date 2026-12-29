import CriticalFK.S09StatementsAssembly
import CriticalFK.F06Final

/-! The typed step `S09.SphereRecovery` (page 78) is F06's theorem `sphere_recovery`. -/
namespace CriticalFK.P194

theorem SphereRecovery_of : S09.SphereRecovery := by
  intro X _ Y _ hY hX G hG hd hl ε hε
  exact F06.sphere_recovery hY hX G hG hd hl hε

end CriticalFK.P194
