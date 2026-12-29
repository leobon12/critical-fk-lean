import CriticalFK.P481Cap
import CriticalFK.I01DefsJoinedDisk

/-! P1342: the capped disk of the selector `I01.joinedDisk` exists for every positive perimeter.
`P506.JoinedDiskRealization_of` now speaks of the coloured selector `Coloured.joinedAt`; the
readers of Section 7 use `joinedDisk`. -/
noncomputable section
namespace CriticalFK.P1342

theorem joined_exists (p : ℕ) (hp : 0 < p) (D : S03.Disk p) :
    ∃ J, I01.joinedDisk D = some J ∧ J.Exact := by
  obtain ⟨J, hb, h, hr⟩ := P481.exists_joined ⟨p, D⟩ hp false
  exact I01.joinedDisk_spec D ⟨J, by simpa using hb, h.flip, h.face, h.cross, by simpa using hr⟩

#print axioms joined_exists
end CriticalFK.P1342
