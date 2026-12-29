import CriticalFK.P481Cap
import CriticalFK.I01StatementsSegments

/-! Finite joined-sphere realization, including disks with no interior triangles. -/
noncomputable section
namespace CriticalFK.P506

/-- The already proved capped-disk construction realizes every positive perimeter.
No disk encoding, probability, or limiting theorem is needed. -/
theorem JoinedDiskRealization_of : I01.JoinedDiskRealization := by
  intro red p hp D
  obtain ⟨J, hb, h, hr⟩ := P481.exists_joined ⟨p, D⟩ hp red
  have he : ∃ J : I01.JoinedDisk p D, I01.Coloured.ExactAt red J :=
    ⟨J, hb, h.flip, h.face, h.cross, hr⟩
  exact ⟨he.choose, by simp [I01.Coloured.joinedAt, he], he.choose_spec⟩

#print axioms JoinedDiskRealization_of

end CriticalFK.P506
