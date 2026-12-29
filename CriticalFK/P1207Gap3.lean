import CriticalFK.P1207Assembly
import CriticalFK.P1065Plan
theorem CriticalFK.P1207.Gap3_of : CriticalFK.P1065.Gap3 := by
  intro a b ρ σ _ _ hρ hσ
  obtain ⟨ι, hι, d, P, hd, hA⟩ := CriticalFK.P1207.Gap3_corrected a b ρ σ hρ hσ
  exact ⟨ι, hι, d, P, fun n => ⟨(hd n).1, (hd n).2, (hd n).3, (hd n).4⟩, hA⟩
