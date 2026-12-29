import CriticalFK.P1931Tips
import CriticalFK.P1931Repair

/-! P1931: the ring of the aperture and the helper block (`P1488.GapSeam`), in the repaired form of `P1931Repair.lean`:
the near and the far set of the first stage are three free stars apart. -/
noncomputable section
open Set
namespace CriticalFK.P1931
open P579 P1488

theorem GapSeam_of : CriticalFK.P1931.GapSeamApart := by
  intro e d he hh
  obtain ⟨L, hL⟩ := GapSeam_repaired e d he hh
  exact ⟨L, fun r P hr hP n n' M M' W W' R tw ap =>
    hL r P hr hP n n' M M' W W' R tw (ap.mono_left (starHull_iterate_mono _ _ (k := 0) (m := 3) (by norm_num)))⟩

end CriticalFK.P1931
