import CriticalFK.P06BallotTilt
import CriticalFK.S04Statements3

/-! `S04.BallotGeneral` is P06's endpoint-tilted ballot estimate. -/

noncomputable section
open MeasureTheory

namespace CriticalFK.P95

/-- `BallotGeneral`, without any hypothesis. -/
theorem BallotGeneral_of : CriticalFK.S04.BallotGeneral := by
  intro B hB
  obtain ⟨C, hC, h⟩ := P06.endpoint_tilted_ballot B hB
  exact ⟨C, hC, fun d Ω _ P W hW s f hf n hn hs ho y hy j =>
    h P W hW s f hf n hn hs ho y hy j⟩

end CriticalFK.P95
