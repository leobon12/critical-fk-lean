import CriticalFK.P609Plan

/-! P988: assembly outline for the three surface properties. -/
set_option autoImplicit false
noncomputable section
namespace CriticalFK.P988
open P609

theorem Gap5_outline
    (charts : SameNodes → Charts)
    (cells : S43.U6_1a → S41.C2 → TreeCells → SameNodes → Cells)
    (cover : S43.U6_1a → TreeLayer → SameNodes → Cover) : Gap5 := by
  intro h c2 ht hc hn
  exact ⟨charts hn, cells h c2 hc hn, cover h ht hn⟩

end CriticalFK.P988
