import CriticalFK.P2243Seen

/-! P2243, end result: `Heads` from the exchange of the text of `I01.actualBlockSeeds` alone. After the exchange `Installed` is `fun _ _ _ _ _ => rfl`. -/
namespace CriticalFK.P2243

theorem Heads_of_installed (h : CriticalFK.P2243.Installed) : CriticalFK.P2243.Heads := heads_of_installed h

theorem Heads_of : CriticalFK.P2243.Heads := Heads_of_installed installed

end CriticalFK.P2243
