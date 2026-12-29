import CriticalFK.P2243Fresh
import CriticalFK.P2243One
import CriticalFK.P2243Mean
import CriticalFK.P2243Even
import CriticalFK.P2243Modes

/-! P2243, Way B: the law of the new private tapes, without hypotheses. -/
namespace CriticalFK.P2243

/-- **`P1404.slice` for the new tapes**: on the good charts raw key and new tapes are independent, and the tapes have the reference law. -/
theorem shownSlice_of : ShownSlice := shown_slice blind_of headEven_of mean_of oneBlock_of

end CriticalFK.P2243
