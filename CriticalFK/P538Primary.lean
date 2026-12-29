import CriticalFK.S48StatementsFan
import CriticalFK.I01StatementsCoupling

/-! The Section 5 pair extraction has exactly the primary-extraction contract.
Only the order of its existential witnesses differs. -/
noncomputable section

namespace CriticalFK.P538

theorem PrimaryExtractionExists_of (h : S48.PairExtraction) :
    I01.PrimaryExtractionExists := by
  intro P hP hlim
  obtain ⟨r, hr, Ω, m, p, hs, hp⟩ := h P hP hlim
  exact ⟨r, Ω, m, p, hr, hs, hp⟩

end CriticalFK.P538
